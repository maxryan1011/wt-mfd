```kotlin
package com.max.wtmfd

import android.app.Activity
import android.content.Context
import android.graphics.*
import android.hardware.Sensor
import android.hardware.SensorEvent
import android.hardware.SensorEventListener
import android.hardware.SensorManager
import android.media.AudioAttributes
import android.media.AudioManager
import android.media.SoundPool
import android.media.ToneGenerator
import android.os.Build
import android.os.Bundle
import android.os.VibrationEffect
import android.os.Vibrator
import android.view.MotionEvent
import android.view.View
import android.view.WindowManager
import org.json.JSONArray
import org.json.JSONObject
import java.io.File
import java.io.FileOutputStream
import java.net.HttpURLConnection
import java.net.URL
import java.util.Calendar
import java.util.concurrent.Executors
import kotlin.math.*

data class Telemetry(
    var valid: Boolean = false,
    var demo: Boolean = false,
    var vehicle: String = "STANDBY",
    var ias: Float = 0f,
    var mach: Float = 0f,
    var alt: Float = 0f,
    var vs: Float = 0f,
    var ny: Float = 1f,
    var hdg: Float = 0f,
    var pitch: Float = 0f,
    var roll: Float = 0f,
    var thr: Float = 0f,
    var rpm: Float = -1f,
    var gear: Float = 0f,
    var flaps: Float = 0f,
    var airbrake: Float = 0f,
    var fuel: Float = -1f,
    var fuelMax: Float = -1f,
    var fuelEtaSec: Float = -1f,
    var fire: Boolean = false,
    var overspeed: Boolean = false,
    var alarmKey: String = "",
    var alarmText: String = "",
    var alarmCrit: Boolean = false,
    var alarmWarn: Boolean = false
)

data class MapObj(
    val type: String,
    val x: Float,
    val y: Float,
    val dx: Float,
    val dy: Float,
    val color: String,
    val sx: Float = -1f,
    val sy: Float = -1f,
    val ex: Float = -1f,
    val ey: Float = -1f
)

class MainActivity : Activity(), SensorEventListener {

    companion object {
        const val BASE_URL = "http://127.0.0.1:8090"
    }

    private lateinit var mfdView: MfdView
    private val ioExec = Executors.newSingleThreadExecutor()
    private val netExec = Executors.newSingleThreadExecutor()
    private val bulbExec = Executors.newSingleThreadExecutor()
    @Volatile private var running = false

    val state = Telemetry()
    @Volatile var showMap = false
    @Volatile var mapZoom = 1
    @Volatile var demoMode = false
    @Volatile var audioOn = true
    @Volatile var bulbOn = false
    @Volatile var invPitch = true
    @Volatile var invRoll = false
    @Volatile var vneMode = 0 // 0=OFF, 1=SUB, 2=SUP, 3=M2 (guardado por avión)
    private var vneVehicleKey = "" 

    @Volatile var mapBitmap: Bitmap? = null
    @Volatile var mapGen: Int = -1
    @Volatile var mapObjs: List<MapObj> = emptyList()

    private var lastDmgId = 0
    private var fireActive = false
    private var mutedAlarmKey = ""
    private var lastBulbKey = ""
    private var lastAlarmSoundMs = 0L

    // Suavizado de consumo de combustible (ventana de 5 s)
    private var lastFuel = -1f
    private var lastFuelMs = 0L
    private var burnRate = 0f
    private var burnSamples = 0

    // Acelerómetro (doble toque al borde o golpecito firme para silenciar alarmas)
    private var sensorManager: SensorManager? = null
    private var accelSensor: Sensor? = null
    private var lastAx = 0f
    private var lastAy = 0f
    private var lastAz = 9.81f
    private var accelInitialized = false
    private var lastTapMs = 0L
    private var lastSilenceMs = 0L
    @Volatile var statusFlashText = ""
    @Volatile var statusFlashUntilMs = 0L

    // Audio & vibración
    private var soundPool: SoundPool? = null
    private val soundIds = HashMap<String, Int>()
    private var toneGen: ToneGenerator? = null
    private var vibrator: Vibrator? = null

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        window.addFlags(WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON)
        hideSystemUi()

        val prefs = getSharedPreferences("wt_mfd", Context.MODE_PRIVATE)
        invPitch = prefs.getBoolean("inv_p", true)
        invRoll = prefs.getBoolean("inv_r", false)
        audioOn = prefs.getBoolean("audio_on", true)
        bulbOn = prefs.getBoolean("bulb_on", false)
        mapZoom = prefs.getInt("map_zoom", 1).coerceIn(1, 3)

        vibrator = getSystemService(Context.VIBRATOR_SERVICE) as? Vibrator
        sensorManager = getSystemService(Context.SENSOR_SERVICE) as? SensorManager
        accelSensor = sensorManager?.getDefaultSensor(Sensor.TYPE_ACCELEROMETER)
        initAudio()

        mfdView = MfdView(this)
        setContentView(mfdView)

        running = true
        loadCustomSounds()
        startPollingLoops()
        mfdView.startAnimLoop()
    }

    override fun onResume() {
        super.onResume()
        accelSensor?.let {
            sensorManager?.registerListener(this, it, SensorManager.SENSOR_DELAY_GAME)
        }
    }

    override fun onPause() {
        sensorManager?.unregisterListener(this)
        super.onPause()
    }

    override fun onSensorChanged(event: SensorEvent) {
        if (event.sensor.type != Sensor.TYPE_ACCELEROMETER) return
        val x = event.values[0]
        val y = event.values[1]
        val z = event.values[2]
        if (!accelInitialized) {
            lastAx = x; lastAy = y; lastAz = z
            accelInitialized = true
            return
        }
        val dx = abs(x - lastAx)
        val dy = abs(y - lastAy)
        val dz = abs(z - lastAz)
        lastAx = x; lastAy = y; lastAz = z
        val delta = max(dx, max(dy, dz))

        val now = System.currentTimeMillis()
        if (now - lastSilenceMs < 1400L) return

        val triggered = if (delta > 3.6f) {
            true
        } else if (delta > 1.35f) {
            if (now - lastTapMs in 90L..750L) {
                lastTapMs = 0L
                true
            } else {
                lastTapMs = now
                false
            }
        } else false

        if (triggered) {
            lastSilenceMs = now
            if (state.alarmText.isNotEmpty()) {
                silenceAlarms()
            } else {
                // Retroalimentación rápida para confirmar que el sensor sí respondió
                vibrateTap(18)
                statusFlashText = "TOQUE OK"
                statusFlashUntilMs = now + 1100L
            }
        }
    }

    override fun onAccuracyChanged(sensor: Sensor?, accuracy: Int) {}

    override fun onWindowFocusChanged(hasFocus: Boolean) {
        super.onWindowFocusChanged(hasFocus)
        if (hasFocus) hideSystemUi()
    }

    private fun hideSystemUi() {
        @Suppress("DEPRECATION")
        window.decorView.systemUiVisibility = (
            View.SYSTEM_UI_FLAG_IMMERSIVE_STICKY
                or View.SYSTEM_UI_FLAG_FULLSCREEN
                or View.SYSTEM_UI_FLAG_HIDE_NAVIGATION
                or View.SYSTEM_UI_FLAG_LAYOUT_STABLE
                or View.SYSTEM_UI_FLAG_LAYOUT_HIDE_NAVIGATION
                or View.SYSTEM_UI_FLAG_LAYOUT_FULLSCREEN
        )
    }

    private fun initAudio() {
        try {
            val attrs = AudioAttributes.Builder()
                .setUsage(AudioAttributes.USAGE_ASSISTANCE_SONIFICATION)
                .setContentType(AudioAttributes.CONTENT_TYPE_SONIFICATION)
                .build()
            soundPool = SoundPool.Builder()
                .setMaxStreams(4)
                .setAudioAttributes(attrs)
                .build()
            toneGen = ToneGenerator(AudioManager.STREAM_MUSIC, 85)
        } catch (_: Exception) {}
    }

    fun loadCustomSounds() {
        ioExec.execute {
            try {
                val jsonStr = httpGet("$BASE_URL/api/sounds", 1200) ?: return@execute
                val obj = JSONObject(jsonStr)
                val dir = File(cacheDir, "sounds")
                if (!dir.exists()) dir.mkdirs()

                val keys = obj.keys()
                while (keys.hasNext()) {
                    val key = keys.next().lowercase()
                    val relUrl = obj.optString(key)
                    if (relUrl.isEmpty()) continue
                    val ext = relUrl.substringAfterLast('.', "mp3")
                    val outFile = File(dir, "$key.$ext")
                    try {
                        val bytes = httpGetBytes("$BASE_URL$relUrl", 4000)
                        if (bytes != null && bytes.isNotEmpty()) {
                            FileOutputStream(outFile).use { it.write(bytes) }
                            val id = soundPool?.load(outFile.absolutePath, 1) ?: 0
                            if (id != 0) soundIds[key] = id
                        }
                    } catch (_: Exception) {}
                }
            } catch (_: Exception) {}
        }
    }

    fun playSfx(key: String) {
        if (!audioOn) return
        val id = soundIds[key]
        if (id != null && soundPool != null) {
            soundPool?.play(id, 1f, 1f, 1, 0, 1f)
            return
        }
        try {
            val tone = when (key) {
                "fire" -> ToneGenerator.TONE_SUP_ERROR
                "stall" -> ToneGenerator.TONE_PROP_BEEP2
                "warn" -> ToneGenerator.TONE_PROP_BEEP
                "extinguisher" -> ToneGenerator.TONE_PROP_ACK
                else -> ToneGenerator.TONE_PROP_BEEP
            }
            val dur = if (key == "fire") 220 else 70
            toneGen?.startTone(tone, dur)
        } catch (_: Exception) {}
    }

    fun vibrateTap(ms: Long = 25L) {
        try {
            val v = vibrator ?: return
            if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.O) {
                v.vibrate(VibrationEffect.createOneShot(ms, VibrationEffect.DEFAULT_AMPLITUDE))
            } else {
                @Suppress("DEPRECATION")
                v.vibrate(ms)
            }
        } catch (_: Exception) {}
    }

    fun silenceAlarms() {
        if (state.fire) {
            sendKey("extinguisher")
        } else {
            vibrateTap(40)
            playSfx("click")
        }
        mutedAlarmKey = state.alarmKey
        state.alarmText = ""
        state.alarmCrit = false
        state.alarmWarn = false
        statusFlashText = "SILENCIADO"
        statusFlashUntilMs = System.currentTimeMillis() + 1400L
    }

    fun sendKey(action: String) {
        vibrateTap(30)
        playSfx(if (action == "extinguisher") "extinguisher" else "click")
        if (action == "extinguisher") {
            fireActive = false
            state.fire = false
        }
        if (demoMode) return
        netExec.execute {
            httpPostJson("$BASE_URL/api/key", JSONObject().put("action", action).put("mode", "tap"))
        }
    }

    fun togglePrefsFlag(key: String, value: Boolean) {
        getSharedPreferences("wt_mfd", Context.MODE_PRIVATE).edit().putBoolean(key, value).apply()
    }

    fun cycleMapZoom() {
        mapZoom = if (mapZoom >= 3) 1 else mapZoom + 1
        getSharedPreferences("wt_mfd", Context.MODE_PRIVATE).edit().putInt("map_zoom", mapZoom).apply()
        vibrateTap(22)
        playSfx("click")
    }

    fun vneLabel(): String = when (vneMode) {
        1 -> "SUB"
        2 -> "SUP"
        3 -> "M2"
        else -> "OFF"
    }

    private fun syncVneForVehicle(vehicle: String) {
        if (vehicle.isEmpty() || vehicle == vneVehicleKey) return
        vneVehicleKey = vehicle
        val prefs = getSharedPreferences("wt_mfd", Context.MODE_PRIVATE)
        vneMode = prefs.getInt("vne_$vehicle", 0).coerceIn(0, 3)
    }

    fun cycleVneMode() {
        vneMode = (vneMode + 1) % 4
        if (state.vehicle.isNotEmpty()) {
            getSharedPreferences("wt_mfd", Context.MODE_PRIVATE)
                .edit().putInt("vne_${state.vehicle}", vneMode).apply()
        }
        vibrateTap(22)
        playSfx("click")
    }

    private fun startPollingLoops() {
        Thread {
            var demoTick = 0f
            var lastDemoPhase = -1
            while (running) {
                try {
                    if (demoMode) {
                        demoTick += 0.07f
                        val phase = ((demoTick / 3.5f).toInt()) % 3
                        if (phase != lastDemoPhase) {
                            lastDemoPhase = phase
                            mutedAlarmKey = ""
                            state.fire = (phase == 2)
                        }
                        state.valid = true
                        state.demo = true
                        state.vehicle = "F-102A (DEMO)"
                        state.ias = if (phase == 1) 1250f else 820f + sin(demoTick) * 90f
                        state.mach = if (phase == 1) 0.99f else 0.78f + sin(demoTick) * 0.06f
                        state.alt = 2400f + cos(demoTick * 0.5f) * 200f
                        state.vs = sin(demoTick * 0.5f) * 14f
                        state.ny = if (phase == 2) 9.4f else if (phase == 1) 7.6f else 1.1f + abs(sin(demoTick)) * 2.2f
                        state.hdg = (demoTick * 12f) % 360f
                        state.pitch = sin(demoTick * 0.7f) * 16f
                        state.roll = sin(demoTick * 0.45f) * 32f
                        state.thr = (sin(demoTick * 0.35f) * 0.5f + 0.5f) * 108f
                        state.rpm = (sin(demoTick * 0.35f) * 0.5f + 0.5f) * 100f
                        state.gear = 0f
                        state.flaps = 25f
                        state.airbrake = if (phase == 1) 100f else 0f
                        state.fuel = 850f
                        state.fuelMax = 1800f
                        state.fuelEtaSec = 540f
                        evalAlarmsAndBulb()
                        Thread.sleep(45)
                        continue
                    }

                    val stRaw = httpGet("$BASE_URL/api/state", 550)
                    val indRaw = httpGet("$BASE_URL/api/indicators", 550)
                    if (stRaw != null && indRaw != null) {
                        val st = JSONObject(stRaw)
                        val ind = JSONObject(indRaw)
                        val stValid = st.optBoolean("valid", false) || st.optString("valid") == "true"
                        val indValid = ind.optBoolean("valid", false) || ind.optString("valid") == "true"
                        val fuelNow = pickDouble(st, "Mfuel, kg", -1.0).toFloat()
                        val iasNow = pickDouble(st, "IAS, km/h", 0.0).toFloat()
                        val inHangar = !indValid && fuelNow <= 0f && iasNow <= 5f

                        if ((stValid || indValid) && !inHangar) {
                            state.valid = true
                            state.demo = false
                            state.vehicle = ind.optString("type", "AVIÓN ACTIVO")
                            state.ias = iasNow
                            state.mach = pickDouble(st, "M", 0.0).toFloat()
                            state.alt = pickDouble(st, "H, m", 0.0).toFloat()
                            state.vs = pickDouble(st, "Vy, m/s", 0.0).toFloat()
                            state.ny = pickDouble(st, "Ny", 1.0).toFloat()
                            state.hdg = pickDouble(ind, "compass", pickDouble(ind, "compass1", 0.0)).toFloat()
                            state.pitch = pickDouble(ind, "aviahorizon_pitch", 0.0).toFloat()
                            state.roll = pickDouble(ind, "aviahorizon_roll", 0.0).toFloat()
                            state.thr = pickDouble(st, "throttle 1, %", pickDouble(st, "throttle, %", 0.0)).toFloat()
                            state.rpm = pickDouble(st, "RPM 1", pickDouble(st, "RPM 2", pickDouble(st, "RPM", -1.0))).toFloat()
                            state.gear = pickDouble(st, "gear, %", 0.0).toFloat()
                            state.flaps = pickDouble(st, "flaps, %", 0.0).toFloat()
                            state.airbrake = pickDouble(st, "airbrake, %", 0.0).toFloat()
                            state.fuel = fuelNow
                            state.fuelMax = pickDouble(st, "Mfuel0, kg", -1.0).toFloat()
                            state.fire = fireActive
                            updateFuelEta(fuelNow)
                        } else {
                            state.valid = false
                            state.vehicle = "STANDBY"
                            state.thr = 0f
                            fireActive = false
                            state.fire = false
                            mutedAlarmKey = ""
                            resetFuelEta()
                        }
                    } else {
                        state.valid = false
                        state.vehicle = "SIN CONEXIÓN"
                        state.thr = 0f
                    }
                    evalAlarmsAndBulb()
                } catch (_: Exception) {}
                try { Thread.sleep(65) } catch (_: Exception) {}
            }
        }.start()

        Thread {
            while (running) {
                try {
                    if (!demoMode && state.valid) {
                        pollHudDamage()
                        if (showMap) pollMap()
                    }
                } catch (_: Exception) {}
                try { Thread.sleep(750) } catch (_: Exception) {}
            }
        }.start()
    }

    private fun resetFuelEta() {
        lastFuel = -1f
        lastFuelMs = 0L
        burnRate = 0f
        burnSamples = 0
        state.fuelEtaSec = -1f
    }

    private fun updateFuelEta(fuel: Float) {
        if (fuel <= 0f) { resetFuelEta(); return }
        val now = System.currentTimeMillis()
        if (lastFuel > 0f && lastFuelMs > 0L) {
            val dt = (now - lastFuelMs) / 1000f
            val df = lastFuel - fuel
            if (df < -5f) {
                resetFuelEta()
                return
            } else if (dt >= 5f && df >= 0f) {
                val inst = df / dt
                if (inst < 30f) {
                    burnRate = if (burnSamples == 0) inst else burnRate * 0.88f + inst * 0.12f
                    burnSamples++
                }
                lastFuel = fuel
                lastFuelMs = now
            }
        } else {
            lastFuel = fuel
            lastFuelMs = now
        }
        state.fuelEtaSec = if (burnSamples >= 2 && burnRate > 0.08f) fuel / burnRate else -1f
    }

    private fun evalAlarmsAndBulb() {
        var rawKey = ""
        var text = ""
        var crit = false
        var warn = false
        var overspd = false

        if (state.valid) {
            val gCrit = state.ny >= 9f || state.ny <= -4f
            val gWarn = !gCrit && (state.ny >= 7f || state.ny <= -3f)
            val stallCrit = state.alt > 30f && state.gear <= 5f && state.ias > 15f && state.ias < 145f
            syncVneForVehicle(state.vehicle)
            overspd = when (vneMode) {
                1 -> state.mach >= 0.90f || state.ias >= 1000f
                2 -> state.mach >= 1.22f || state.ias >= 1380f
                3 -> state.mach >= 2.00f
                else -> false
            }
            val fuelPct = if (state.fuelMax > 0f && state.fuel >= 0f) (state.fuel / state.fuelMax) * 100f else 100f
            val fuelCrit = state.fuel > 0f && ((state.fuelEtaSec > 0f && state.fuelEtaSec <= 60f) || fuelPct <= 2f)
            val fuelLow = !fuelCrit && state.fuel > 0f && ((state.fuelEtaSec > 0f && state.fuelEtaSec <= 150f) || fuelPct <= 5f)

            when {
                state.fire -> { rawKey = "FIRE"; text = "INCENDIO · TOCA: EXTINTOR [X]"; crit = true }
                gCrit -> { rawKey = "GCRIT"; text = "EXCESO DE G (${String.format("%.1f", state.ny)}G)"; crit = true }
                overspd -> { rawKey = "OVERSPD"; text = "SOBREVEL. (M ${String.format("%.2f", state.mach)})"; crit = true }
                stallCrit -> { rawKey = "STALL"; text = "PÉRDIDA / STALL"; crit = true }
                fuelCrit -> { rawKey = "FCRIT"; text = "COMB. CRÍTICO"; crit = true }
                gWarn -> { rawKey = "GWARN"; text = "G ALTA (${String.format("%.1f", state.ny)}G)"; warn = true }
                fuelLow -> { rawKey = "FLOW"; text = "COMB. BAJO"; warn = true }
            }
        }

        // Si la condición ya desapareció sola, quitamos el silencio para que avise si vuelve
        if (rawKey != mutedAlarmKey && rawKey.isEmpty()) {
            mutedAlarmKey = ""
        }
        state.overspeed = overspd
        state.alarmKey = rawKey
        val isMuted = rawKey.isNotEmpty() && rawKey == mutedAlarmKey
        if (isMuted) {
            state.alarmText = ""
            state.alarmCrit = false
            state.alarmWarn = false
        } else {
            state.alarmText = text
            state.alarmCrit = crit
            state.alarmWarn = warn
        }

        val now = System.currentTimeMillis()
        if (!isMuted && (crit || warn) && now - lastAlarmSoundMs > 2800L) {
            lastAlarmSoundMs = now
            if (state.fire) playSfx("fire")
            else if (rawKey == "STALL") playSfx("stall")
            else playSfx("warn")
            if (crit) vibrateTap(80)
        }

        if (bulbOn) {
            val h = Calendar.getInstance().get(Calendar.HOUR_OF_DAY)
            val night = h >= 20 || h < 6
            val nextState: String
            val thrBucket = (state.thr / 8f).roundToInt() * 8
            when {
                !isMuted && state.fire -> nextState = "fire"           // Amarillo parpadeo rápido
                !isMuted && (crit || warn) -> nextState = "alarm"      // Verde parpadeo
                !state.valid || state.thr <= 1f -> nextState = "off"   // Apagado con 0% o hangar
                else -> nextState = "throttle"                         // Naranja -> rojo, PDE = rojo puro
            }
            val key = "$nextState|$night|${if (nextState == "throttle") thrBucket else 0}"
            if (key != lastBulbKey) {
                lastBulbKey = key
                bulbExec.execute {
                    val body = JSONObject()
                        .put("state", nextState)
                        .put("thr", state.thr.toDouble())
                        .put("enabled", true)
                        .put("night", night)
                    httpPostJson("$BASE_URL/api/bulb", body)
                }
            }
        }
    }

    private fun pollHudDamage() {
        val raw = httpGet("$BASE_URL/api/hudmsg?lastEvt=0&lastDmg=$lastDmgId", 600) ?: return
        val obj = JSONObject(raw)
        val arr = obj.optJSONArray("damage") ?: return
        for (i in 0 until arr.length()) {
            val item = arr.optJSONObject(i) ?: continue
            val id = item.optInt("id", lastDmgId)
            if (id > lastDmgId) lastDmgId = id
            val msg = item.optString("msg", "").lowercase()
            if (msg.contains("shot down") || msg.contains("ha derribado")) continue
            if (msg.contains("fire") || msg.contains("incendio") || msg.contains("en llamas")) {
                fireActive = true
                if (mutedAlarmKey == "FIRE") mutedAlarmKey = ""
            }
        }
    }

    private fun pollMap() {
        val infoRaw = httpGet("$BASE_URL/api/map_info.json", 600) ?: return
        val info = JSONObject(infoRaw)
        if (!info.optBoolean("valid", false)) return
        val gen = info.optInt("map_generation", -1)
        if (gen != mapGen || mapBitmap == null) {
            val bytes = httpGetBytes("$BASE_URL/api/map.img?gen=$gen", 2000)
            if (bytes != null) {
                mapBitmap = BitmapFactory.decodeByteArray(bytes, 0, bytes.size)
                mapGen = gen
            }
        }
        val objsRaw = httpGet("$BASE_URL/api/map_obj.json", 600) ?: return
        val arr = JSONArray(objsRaw)
        val list = ArrayList<MapObj>(arr.length())
        for (i in 0 until arr.length()) {
            val o = arr.optJSONObject(i) ?: continue
            list.add(
                MapObj(
                    type = o.optString("type", ""),
                    x = o.optDouble("x", 0.5).toFloat(),
                    y = o.optDouble("y", 0.5).toFloat(),
                    dx = o.optDouble("dx", 0.0).toFloat(),
                    dy = o.optDouble("dy", -1.0).toFloat(),
                    color = o.optString("color", "#00ff66"),
                    sx = o.optDouble("sx", -1.0).toFloat(),
                    sy = o.optDouble("sy", -1.0).toFloat(),
                    ex = o.optDouble("ex", -1.0).toFloat(),
                    ey = o.optDouble("ey", -1.0).toFloat()
                )
            )
        }
        mapObjs = list
    }

    private fun pickDouble(obj: JSONObject, key: String, fallback: Double): Double {
        return if (obj.has(key) && !obj.isNull(key)) obj.optDouble(key, fallback) else fallback
    }

    private fun httpGet(urlStr: String, timeoutMs: Int): String? {
        return try {
            val conn = (URL(urlStr).openConnection() as HttpURLConnection).apply {
                connectTimeout = timeoutMs
                readTimeout = timeoutMs
                requestMethod = "GET"
            }
            if (conn.responseCode in 200..299) conn.inputStream.bufferedReader().use { it.readText() } else null
        } catch (_: Exception) { null }
    }

    private fun httpGetBytes(urlStr: String, timeoutMs: Int): ByteArray? {
        return try {
            val conn = (URL(urlStr).openConnection() as HttpURLConnection).apply {
                connectTimeout = timeoutMs
                readTimeout = timeoutMs
                requestMethod = "GET"
            }
            if (conn.responseCode in 200..299) conn.inputStream.use { it.readBytes() } else null
        } catch (_: Exception) { null }
    }

    private fun httpPostJson(urlStr: String, body: JSONObject) {
        try {
            val conn = (URL(urlStr).openConnection() as HttpURLConnection).apply {
                connectTimeout = 900
                readTimeout = 900
                requestMethod = "POST"
                doOutput = true
                setRequestProperty("Content-Type", "application/json")
            }
            conn.outputStream.use { it.write(body.toString().toByteArray(Charsets.UTF_8)) }
            conn.responseCode
        } catch (_: Exception) {}
    }

    override fun onDestroy() {
        running = false
        sensorManager?.unregisterListener(this)
        mfdView.stopAnimLoop()
        soundPool?.release()
        toneGen?.release()
        ioExec.shutdownNow()
        netExec.shutdownNow()
        bulbExec.shutdownNow()
        super.onDestroy()
    }
}

class MfdView(private val act: MainActivity) : View(act) {

    private val green = Color.rgb(0, 255, 102)
    private val greenDim = Color.rgb(0, 145, 58)
    private val cyan = Color.rgb(0, 230, 255)
    private val groundDark = Color.rgb(2, 22, 10)
    private val amber = Color.rgb(255, 190, 40)
    private val red = Color.rgb(255, 55, 50)

    private val bgPaint = Paint().apply { color = Color.BLACK; style = Paint.Style.FILL }
    private val linePaint = Paint(Paint.ANTI_ALIAS_FLAG).apply { color = green; strokeWidth = 2.5f; style = Paint.Style.STROKE }
    private val thinPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply { color = greenDim; strokeWidth = 1.6f; style = Paint.Style.STROKE }
    private val dashPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = cyan
        strokeWidth = 2.6f
        style = Paint.Style.STROKE
        pathEffect = DashPathEffect(floatArrayOf(12f, 8f), 0f)
    }
    private val fillPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply { style = Paint.Style.FILL }
    private val textPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply { color = green; typeface = Typeface.MONOSPACE; isFakeBoldText = true }

    private val btnRects = Array(5) { RectF() }
    private val topBtnRects = Array(3) { RectF() }
    private val centerRect = RectF()
    private val speedCardRect = RectF()
    private val alarmBannerRect = RectF()

    private var smoothPitch = 0f
    private var smoothRoll = 0f
    private var smoothHdg = 0f
    @Volatile private var animActive = false

    private val frameRunnable = object : Runnable {
        override fun run() {
            if (!animActive) return
            val st = act.state
            val k = 0.28f
            smoothPitch += (st.pitch - smoothPitch) * k
            smoothRoll += (st.roll - smoothRoll) * k
            val dh = ((st.hdg - smoothHdg + 540f) % 360f) - 180f
            smoothHdg = (smoothHdg + dh * k + 360f) % 360f
            invalidate()
            postOnAnimation(this)
        }
    }

    fun startAnimLoop() {
        if (!animActive) {
            animActive = true
            postOnAnimation(frameRunnable)
        }
    }

    fun stopAnimLoop() {
        animActive = false
        removeCallbacks(frameRunnable)
    }

    override fun onDraw(c: Canvas) {
        val w = width.toFloat()
        val h = height.toFloat()
        val st = act.state

        c.drawRect(0f, 0f, w, h, bgPaint)

        val pad = 12f
        val topH = h * 0.11f
        val botH = h * 0.17f
        val mainTop = topH + pad
        val mainBot = h - botH - pad

        linePaint.color = if (st.alarmCrit) red else if (st.alarmWarn) amber else green
        linePaint.strokeWidth = 3f
        c.drawRoundRect(pad / 2, pad / 2, w - pad / 2, h - pad / 2, 14f, 14f, linePaint)

        textPaint.textAlign = Paint.Align.LEFT
        textPaint.textSize = topH * 0.34f
        textPaint.color = if (st.valid) green else amber
        val status = if (st.demo) "DEMO" else if (st.valid) "LIVE" else "STANDBY"
        val flash = if (System.currentTimeMillis() < act.statusFlashUntilMs) "  [${act.statusFlashText}]" else ""
        c.drawText("● $status  ${st.vehicle}$flash", pad * 1.6f, topH * 0.62f, textPaint)

        val tbW = w * 0.105f
        val tbGap = 10f
        val tbLabels = arrayOf(
            if (act.audioOn) "AUD:ON" else "AUDIO",
            if (act.bulbOn) "FOCO:ON" else "FOCO",
            if (act.demoMode) "DEMO:ON" else "DEMO"
        )
        val tbActive = booleanArrayOf(act.audioOn, act.bulbOn, act.demoMode)
        for (i in 0..2) {
            val right = w - pad * 1.5f - (2 - i) * (tbW + tbGap)
            val left = right - tbW
            topBtnRects[i].set(left, pad * 1.1f, right, topH - pad * 0.2f)
            fillPaint.color = if (tbActive[i]) Color.rgb(0, 58, 24) else Color.BLACK
            c.drawRoundRect(topBtnRects[i], 8f, 8f, fillPaint)
            linePaint.color = if (tbActive[i]) green else greenDim
            linePaint.strokeWidth = 2f
            c.drawRoundRect(topBtnRects[i], 8f, 8f, linePaint)
            textPaint.textAlign = Paint.Align.CENTER
            textPaint.textSize = topH * 0.27f
            textPaint.color = if (tbActive[i]) green else greenDim
            c.drawText(tbLabels[i], topBtnRects[i].centerX(), topBtnRects[i].centerY() + topH * 0.09f, textPaint)
        }

        val sideW = w * 0.24f
        speedCardRect.set(pad * 1.4f, mainTop, pad * 1.4f + sideW, mainBot)
        val leftRect = speedCardRect
        val rightRect = RectF(w - pad * 1.4f - sideW, mainTop, w - pad * 1.4f, mainBot)
        centerRect.set(leftRect.right + pad, mainTop, rightRect.left - pad, mainBot)

        drawSpeedCard(c, leftRect, st)
        if (act.showMap) {
            drawMapCard(c, centerRect)
        } else {
            drawBendixBlackGreenHorizon(c, centerRect, smoothPitch, smoothRoll)
        }
        drawAltCard(c, rightRect, st, smoothHdg)

        if (st.alarmText.isNotEmpty()) {
            alarmBannerRect.set(centerRect.left + 12f, centerRect.top + 10f, centerRect.right - 12f, centerRect.top + 56f)
            fillPaint.color = if (st.alarmCrit) Color.argb(235, 145, 0, 0) else Color.argb(225, 130, 85, 0)
            c.drawRoundRect(alarmBannerRect, 8f, 8f, fillPaint)
            linePaint.color = if (st.alarmCrit) red else amber
            linePaint.strokeWidth = 2.5f
            c.drawRoundRect(alarmBannerRect, 8f, 8f, linePaint)
            textPaint.textAlign = Paint.Align.CENTER
            textPaint.color = Color.WHITE
            textPaint.textSize = 21f
            c.drawText("⚠ ${st.alarmText}  [SILENCIAR]", alarmBannerRect.centerX(), alarmBannerRect.centerY() + 8f, textPaint)
        } else {
            alarmBannerRect.setEmpty()
        }

        val gap = 11f
        val totalW = w - pad * 2.8f
        val bw = (totalW - gap * 4f) / 5f
        val labels = arrayOf("TREN [G]", "FLAPS [F]", "AERO [H]", "EXTINT [X]", if (act.showMap) "HORIZ." else "MAPA")
        for (i in 0..4) {
            val left = pad * 1.4f + i * (bw + gap)
            val r = btnRects[i]
            r.set(left, mainBot + pad, left + bw, h - pad * 1.2f)

            val isFireBtn = (i == 3 && st.fire)
            val isAeroOn = (i == 2 && st.airbrake >= 5f)
            val isMapBtn = (i == 4 && act.showMap)
            fillPaint.color = when {
                isFireBtn -> Color.rgb(120, 10, 10)
                isAeroOn -> Color.rgb(72, 48, 0)
                isMapBtn -> Color.rgb(0, 62, 26)
                else -> Color.rgb(3, 18, 8)
            }
            c.drawRoundRect(r, 12f, 12f, fillPaint)
            linePaint.color = when {
                isFireBtn -> red
                isAeroOn -> amber
                else -> green
            }
            linePaint.strokeWidth = if (isFireBtn || isMapBtn || isAeroOn) 4f else 2.5f
            c.drawRoundRect(r, 12f, 12f, linePaint)

            textPaint.textAlign = Paint.Align.CENTER
            textPaint.color = if (isFireBtn) Color.WHITE else if (isAeroOn) amber else green
            textPaint.textSize = botH * 0.22f
            val yOff = if (i <= 2) r.centerY() - 2f else r.centerY() + 8f
            c.drawText(labels[i], r.centerX(), yOff, textPaint)

            if (i == 0) {
                val dotColor = when {
                    st.gear >= 95f -> green
                    st.gear <= 5f -> red
                    else -> amber
                }
                fillPaint.color = dotColor
                for (d in -1..1) {
                    c.drawCircle(r.centerX() + d * 24f, r.bottom - 20f, 7f, fillPaint)
                }
            }
            if (i == 1) {
                textPaint.textSize = botH * 0.19f
                textPaint.color = amber
                c.drawText("${st.flaps.roundToInt()}%", r.centerX(), r.bottom - 14f, textPaint)
            }
            if (i == 2) {
                textPaint.textSize = botH * 0.19f
                textPaint.color = if (isAeroOn) amber else greenDim
                c.drawText(if (isAeroOn) "${st.airbrake.roundToInt()}%" else "OFF", r.centerX(), r.bottom - 14f, textPaint)
            }
        }
    }

    private fun drawSpeedCard(c: Canvas, r: RectF, st: Telemetry) {
        fillPaint.color = Color.BLACK
        c.drawRoundRect(r, 12f, 12f, fillPaint)
        linePaint.color = if (st.overspeed || st.ny >= 9f || st.ny <= -4f) red else green
        linePaint.strokeWidth = 2.5f
        c.drawRoundRect(r, 12f, 12f, linePaint)

        textPaint.textAlign = Paint.Align.LEFT
        textPaint.color = greenDim
        textPaint.textSize = 18f
        c.drawText("IAS  KM/H", r.left + 16f, r.top + 32f, textPaint)

        textPaint.color = if (st.overspeed) red else green
        textPaint.textSize = r.width() * 0.27f
        c.drawText("${st.ias.roundToInt()}", r.left + 16f, r.top + 112f, textPaint)

        textPaint.textSize = 24f
        textPaint.color = if (st.overspeed) red else amber
        c.drawText("M ${String.format("%.2f", st.mach)}", r.left + 16f, r.top + 158f, textPaint)

        if (st.rpm >= 0f) {
            textPaint.textSize = 20f
            textPaint.color = if (st.rpm >= 95f) amber else green
            val rpmTxt = if (st.rpm <= 125f) "RPM ${st.rpm.roundToInt()}%" else "RPM ${st.rpm.roundToInt()}"
            c.drawText(rpmTxt, r.left + 16f, r.top + 226f, textPaint)
        }
        textPaint.textSize = 17f
        textPaint.color = if (act.vneMode == 0) greenDim else amber
        c.drawText("VNE: ${act.vneLabel()}", r.left + 16f, r.top + 252f, textPaint)

        val isPde = st.thr > 101f
        textPaint.color = if (isPde) red else green
        val thrTxt = if (isPde) "PDE ${st.thr.roundToInt()}%" else "THR ${st.thr.roundToInt()}%"
        c.drawText(thrTxt, r.left + 16f, r.top + 196f, textPaint)

        val gColor = when {
            st.ny >= 9f || st.ny <= -4f -> red
            st.ny >= 7f || st.ny <= -3f -> amber
            else -> green
        }
        textPaint.color = gColor
        textPaint.textSize = 36f
        c.drawText("${String.format("%.1f", st.ny)} G", r.left + 16f, r.bottom - 26f, textPaint)
    }

    private fun drawAltCard(c: Canvas, r: RectF, st: Telemetry, hdgDisplay: Float) {
        fillPaint.color = Color.BLACK
        c.drawRoundRect(r, 12f, 12f, fillPaint)
        linePaint.color = green
        linePaint.strokeWidth = 2.5f
        c.drawRoundRect(r, 12f, 12f, linePaint)

        textPaint.textAlign = Paint.Align.LEFT
        textPaint.color = greenDim
        textPaint.textSize = 18f
        c.drawText("ALT  METROS", r.left + 16f, r.top + 32f, textPaint)

        textPaint.color = green
        textPaint.textSize = r.width() * 0.24f
        c.drawText("${st.alt.roundToInt()}", r.left + 16f, r.top + 112f, textPaint)

        val sign = if (st.vs >= 0f) "+" else ""
        textPaint.textSize = 24f
        textPaint.color = if (st.vs < -15f) amber else green
        c.drawText("V/S $sign${String.format("%.1f", st.vs)} m/s", r.left + 16f, r.top + 158f, textPaint)

        textPaint.color = green
        c.drawText("HDG ${String.format("%03d", ((hdgDisplay.roundToInt() % 360) + 360) % 360)}°", r.left + 16f, r.top + 196f, textPaint)

        val etaTxt = if (st.fuelEtaSec > 0f && st.fuelEtaSec < 7200f) {
            val s = st.fuelEtaSec.roundToInt()
            "~${s / 60}:${String.format("%02d", s % 60)}"
        } else ""
        val fTxt = if (st.fuel >= 0f) "COMB ${st.fuel.roundToInt()}kg $etaTxt" else "COMB --"
        textPaint.textSize = 19f
        textPaint.color = if (st.alarmText.contains("COMB")) amber else green
        c.drawText(fTxt, r.left + 16f, r.bottom - 26f, textPaint)
    }

    private fun drawBendixBlackGreenHorizon(c: Canvas, r: RectF, pitchDeg: Float, rollDeg: Float) {
        c.save()
        val path = Path().apply { addRoundRect(r, 14f, 14f, Path.Direction.CW) }
        c.clipPath(path)

        val cx = r.centerX()
        val cy = r.centerY()
        val pxPerDeg = min(r.width(), r.height()) / 54f
        val effRoll = if (act.invRoll) -rollDeg else rollDeg
        val effPitch = if (act.invPitch) -pitchDeg else pitchDeg
        val pitchPx = effPitch.coerceIn(-45f, 45f) * pxPerDeg

        c.save()
        c.translate(cx, cy)
        c.rotate(-effRoll)
        c.translate(0f, pitchPx)

        val big = max(r.width(), r.height()) * 2.2f
        fillPaint.color = Color.BLACK
        c.drawRect(-big, -big, big, 0f, fillPaint)
        fillPaint.color = groundDark
        c.drawRect(-big, 0f, big, big, fillPaint)

        thinPaint.color = Color.argb(65, 0, 255, 102)
        thinPaint.strokeWidth = 1.2f
        var hy = 22f
        while (hy < big * 0.45f) {
            c.drawLine(-big, hy, big, hy, thinPaint)
            hy += 26f
        }

        linePaint.color = green
        linePaint.strokeWidth = 3f
        c.drawLine(-big, 0f, big, 0f, linePaint)

        textPaint.color = green
        textPaint.textSize = 20f
        for (deg in -30..30 step 5) {
            if (deg == 0) continue
            val y = -deg * pxPerDeg
            val absD = abs(deg)
            val halfW = if (absD % 10 == 0) min(r.width() * 0.22f, 76f) else min(r.width() * 0.10f, 34f)
            linePaint.strokeWidth = if (absD % 10 == 0) 2.6f else 1.6f
            c.drawLine(-halfW, y, halfW, y, linePaint)
            if (absD % 10 == 0) {
                textPaint.textAlign = Paint.Align.RIGHT
                c.drawText("$absD", -halfW - 10f, y + 7f, textPaint)
                textPaint.textAlign = Paint.Align.LEFT
                c.drawText("$absD", halfW + 10f, y + 7f, textPaint)
            }
        }
        c.restore()

        val arcR = min(r.width(), r.height()) * 0.42f
        val arcRect = RectF(cx - arcR, cy - arcR, cx + arcR, cy + arcR)
        linePaint.color = green
        linePaint.strokeWidth = 2.2f
        c.drawArc(arcRect, -145f, 110f, false, linePaint)

        for (deg in intArrayOf(-60, -45, -30, -20, -10, 0, 10, 20, 30, 45, 60)) {
            val rad = Math.toRadians((-90 + deg).toDouble())
            val len = if (deg % 30 == 0) 14f else 8f
            c.drawLine(
                cx + (cos(rad) * arcR).toFloat(),
                cy + (sin(rad) * arcR).toFloat(),
                cx + (cos(rad) * (arcR + len)).toFloat(),
                cy + (sin(rad) * (arcR + len)).toFloat(),
                linePaint
            )
        }

        fillPaint.color = green
        val topTri = Path().apply {
            moveTo(cx, cy - arcR + 2f)
            lineTo(cx - 9f, cy - arcR - 14f)
            lineTo(cx + 9f, cy - arcR - 14f)
            close()
        }
        c.drawPath(topTri, fillPaint)

        c.save()
        c.translate(cx, cy)
        c.rotate(-effRoll)
        val botTri = Path().apply {
            moveTo(0f, -arcR + 3f)
            lineTo(-10f, -arcR + 19f)
            lineTo(10f, -arcR + 19f)
            close()
        }
        c.drawPath(botTri, fillPaint)
        c.restore()

        val sideOff = min(r.width() * 0.28f, 110f)
        val sideW = min(r.width() * 0.09f, 36f)
        fillPaint.color = Color.BLACK
        linePaint.color = green
        linePaint.strokeWidth = 3f
        val leftBar = Path().apply {
            moveTo(cx - sideOff - sideW, cy - 6f)
            lineTo(cx - sideOff, cy - 6f)
            lineTo(cx - sideOff + 10f, cy)
            lineTo(cx - sideOff, cy + 6f)
            lineTo(cx - sideOff - sideW, cy + 6f)
            close()
        }
        val rightBar = Path().apply {
            moveTo(cx + sideOff + sideW, cy - 6f)
            lineTo(cx + sideOff, cy - 6f)
            lineTo(cx + sideOff - 10f, cy)
            lineTo(cx + sideOff, cy + 6f)
            lineTo(cx + sideOff + sideW, cy + 6f)
            close()
        }
        c.drawPath(leftBar, fillPaint); c.drawPath(leftBar, linePaint)
        c.drawPath(rightBar, fillPaint); c.drawPath(rightBar, linePaint)

        val dw = min(r.width() * 0.20f, 84f)
        val dh = min(r.height() * 0.14f, 40f)
        val delta = Path().apply {
            moveTo(cx, cy)
            lineTo(cx - dw, cy + dh)
            lineTo(cx, cy + dh * 0.45f)
            lineTo(cx + dw, cy + dh)
            close()
        }
        c.drawPath(delta, fillPaint)
        c.drawPath(delta, linePaint)
        c.drawLine(cx, cy, cx, cy + dh * 0.45f, linePaint)

        c.restore()

        linePaint.color = green
        linePaint.strokeWidth = 2.8f
        c.drawRoundRect(r, 14f, 14f, linePaint)
    }

    private fun drawMapCard(c: Canvas, r: RectF) {
        c.save()
        val path = Path().apply { addRoundRect(r, 14f, 14f, Path.Direction.CW) }
        c.clipPath(path)

        fillPaint.color = Color.BLACK
        c.drawRect(r, fillPaint)

        val bm = act.mapBitmap
        var baseHeadingTxt = ""
        if (bm != null) {
            val objs = act.mapObjs
            val player = objs.firstOrNull { it.type.equals("aircraft", true) && it.color.contains("fff", true) }
            val side = min(r.width(), r.height()) * act.mapZoom
            val camX = if (act.mapZoom > 1 && player != null) player.x else 0.5f
            val camY = if (act.mapZoom > 1 && player != null) player.y else 0.5f
            val mx = r.centerX() - camX * side
            val my = r.centerY() - camY * side
            val dest = RectF(mx, my, mx + side, my + side)
            val mp = Paint().apply { alpha = 195 }
            c.drawBitmap(bm, null, dest, mp)

            // Pista amiga más cercana y vector punteado cyan
            if (player != null) {
                val px = mx + player.x * side
                val py = my + player.y * side
                var bestDist = Float.MAX_VALUE
                var bestBx = -1f
                var bestBy = -1f
                for (o in objs) {
                    if (o.type.equals("airfield", true) && (o.color.contains("174", true) || o.color.contains("3b", true) || o.color.contains("2e", true) || o.color.contains("00f", true) || o.color.contains("37f", true))) {
                        val bx = if (o.sx >= 0f && o.ex >= 0f) (o.sx + o.ex) / 2f else o.x
                        val by = if (o.sy >= 0f && o.ey >= 0f) (o.sy + o.ey) / 2f else o.y
                        val d = hypot((bx - player.x).toDouble(), (by - player.y).toDouble()).toFloat()
                        if (d < bestDist) {
                            bestDist = d
                            bestBx = bx
                            bestBy = by
                        }
                    }
                }
                if (bestBx >= 0f) {
                    val tx = mx + bestBx * side
                    val ty = my + bestBy * side
                    c.drawLine(px, py, tx, ty, dashPaint)
                    var brg = Math.toDegrees(atan2((bestBx - player.x).toDouble(), -(bestBy - player.y).toDouble()))
                    if (brg < 0) brg += 360.0
                    baseHeadingTxt = "BASE: ${String.format("%03d", brg.roundToInt() % 360)}°"
                }
            }

            for (o in objs) {
                val px = mx + o.x * side
                val py = my + o.y * side
                val isPlayer = o.type.equals("aircraft", true) && o.color.contains("fff", true)
                if (isPlayer) {
                    fillPaint.color = green
                    c.drawCircle(px, py, 8f, fillPaint)
                } else if (o.type.equals("airfield", true)) {
                    fillPaint.color = cyan
                    c.drawCircle(px, py, 6f, fillPaint)
                } else {
                    fillPaint.color = if (o.color.contains("f0", true) || o.color.contains("ff00", true)) red else amber
                    c.drawCircle(px, py, 5f, fillPaint)
                }
            }
        } else {
            textPaint.textAlign = Paint.Align.CENTER
            textPaint.color = greenDim
            textPaint.textSize = 24f
            c.drawText("ESPERANDO MAPA...", r.centerX(), r.centerY(), textPaint)
        }

        // Indicador ZOOM + BASE en la esquina del mapa
        textPaint.textAlign = Paint.Align.LEFT
        textPaint.textSize = 18f
        textPaint.color = green
        c.drawText("ZOOM ${act.mapZoom}X  (TOCA)", r.left + 14f, r.bottom - 14f, textPaint)
        if (baseHeadingTxt.isNotEmpty()) {
            textPaint.textAlign = Paint.Align.RIGHT
            textPaint.color = cyan
            c.drawText(baseHeadingTxt, r.right - 14f, r.bottom - 14f, textPaint)
        }

        c.restore()
        linePaint.color = green
        linePaint.strokeWidth = 2.8f
        c.drawRoundRect(r, 14f, 14f, linePaint)
    }

    override fun onTouchEvent(event: MotionEvent): Boolean {
        if (event.action != MotionEvent.ACTION_DOWN) return true
        val x = event.x
        val y = event.y

        // Prioridad: tocar el banner de alarma para silenciar (o activar extintor si es incendio)
        if (!alarmBannerRect.isEmpty && alarmBannerRect.contains(x, y)) {
            act.silenceAlarms()
            return true
        }

        if (topBtnRects[0].contains(x, y)) {
            act.audioOn = !act.audioOn
            act.togglePrefsFlag("audio_on", act.audioOn)
            act.vibrateTap(20)
            if (act.audioOn) act.playSfx("click")
            return true
        }
        if (topBtnRects[1].contains(x, y)) {
            act.bulbOn = !act.bulbOn
            act.togglePrefsFlag("bulb_on", act.bulbOn)
            act.vibrateTap(20)
            act.playSfx("click")
            return true
        }
        if (topBtnRects[2].contains(x, y)) {
            act.demoMode = !act.demoMode
            act.vibrateTap(20)
            act.playSfx("click")
            return true
        }

        when {
            btnRects[0].contains(x, y) -> { act.sendKey("gear"); return true }
            btnRects[1].contains(x, y) -> { act.sendKey("flaps"); return true }
            btnRects[2].contains(x, y) -> { act.sendKey("airbrake"); return true }
            btnRects[3].contains(x, y) -> { act.sendKey("extinguisher"); return true }
            btnRects[4].contains(x, y) -> {
                act.showMap = !act.showMap
                act.vibrateTap(25)
                act.playSfx("click")
                return true
            }
            speedCardRect.contains(x, y) -> {
                act.cycleVneMode()
                return true
            }
            act.showMap && centerRect.contains(x, y) -> {
                act.cycleMapZoom()
                return true
            }
            !act.showMap && centerRect.contains(x, y) -> {
                act.invPitch = !act.invPitch
                act.togglePrefsFlag("inv_p", act.invPitch)
                act.vibrateTap(18)
                return true
            }
        }
        return true
    }
}
```

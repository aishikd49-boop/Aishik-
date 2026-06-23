package com.example

import android.os.Bundle
import androidx.activity.ComponentActivity
import androidx.activity.compose.setContent
import androidx.activity.enableEdgeToEdge
import androidx.compose.animation.*
import androidx.compose.animation.core.*
import androidx.compose.foundation.*
import androidx.compose.foundation.gestures.detectTapGestures
import androidx.compose.foundation.interaction.MutableInteractionSource
import androidx.compose.foundation.layout.*
import androidx.compose.foundation.shape.CircleShape
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.foundation.text.KeyboardActions
import androidx.compose.foundation.text.KeyboardOptions
import androidx.compose.material.icons.Icons
import androidx.compose.material.icons.filled.*
import androidx.compose.material.icons.outlined.*
import androidx.compose.material.icons.rounded.*
import androidx.compose.material3.*
import androidx.compose.runtime.*
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.blur
import androidx.compose.ui.draw.clip
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.graphics.*
import androidx.compose.ui.graphics.drawscope.Stroke
import androidx.compose.ui.input.pointer.pointerInput
import androidx.compose.ui.platform.LocalFocusManager
import androidx.compose.ui.platform.LocalSoftwareKeyboardController
import androidx.compose.ui.platform.testTag
import androidx.compose.ui.res.stringResource
import androidx.compose.ui.text.font.FontFamily
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.text.input.ImeAction
import androidx.compose.ui.text.style.TextAlign
import androidx.compose.ui.text.style.TextOverflow
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import androidx.lifecycle.ViewModel
import androidx.lifecycle.compose.collectAsStateWithLifecycle
import androidx.lifecycle.viewmodel.compose.viewModel
import com.example.ui.theme.MyApplicationTheme
import kotlinx.coroutines.flow.MutableStateFlow
import kotlinx.coroutines.flow.StateFlow
import kotlinx.coroutines.flow.asStateFlow
import kotlinx.coroutines.flow.update
import kotlin.math.absoluteValue
import kotlin.math.cos
import kotlin.math.sin
import kotlin.math.sqrt
import kotlin.math.min
import kotlin.math.roundToInt

// Constant PI Float to prevent clashing imports
private const val PI_F = 3.1415927f

// ==========================================
// 3D MODEL DATA STRUCTURES & MATH
// ==========================================

data class Vector3(val x: Float, val y: Float, val z: Float)

enum class MeshStyle {
    ICOSAHEDRON,
    UV_SPHERE,
    DOUBLE_RING,
    STAR,
    FUNNEL
}

data class Mesh(val vertices: List<Vector3>, val edges: List<Pair<Int, Int>>) {
    companion object {
        fun createIcosahedron(): Mesh {
            val phi = (1f + sqrt(5f)) / 2f
            val rawVertices = listOf(
                Vector3(-1f, phi, 0f), Vector3(1f, phi, 0f), Vector3(-1f, -phi, 0f), Vector3(1f, -phi, 0f),
                Vector3(0f, -1f, phi), Vector3(0f, 1f, phi), Vector3(0f, -1f, -phi), Vector3(0f, 1f, -phi),
                Vector3(phi, 0f, -1f), Vector3(phi, 0f, 1f), Vector3(-phi, 0f, -1f), Vector3(-phi, 0f, 1f)
            ).map { v ->
                val len = sqrt(v.x * v.x + v.y * v.y + v.z * v.z)
                Vector3(v.x / len, v.y / len, v.z / len)
            }
            
            val edges = mutableListOf<Pair<Int, Int>>()
            for (i in 0 until rawVertices.size) {
                for (j in i + 1 until rawVertices.size) {
                    val dx = rawVertices[i].x - rawVertices[j].x
                    val dy = rawVertices[i].y - rawVertices[j].y
                    val dz = rawVertices[i].z - rawVertices[j].z
                    val dist = sqrt(dx * dx + dy * dy + dz * dz)
                    if (dist in 0.9f..1.2f) {
                        edges.add(Pair(i, j))
                    }
                }
            }
            return Mesh(rawVertices, edges)
        }

        fun createUVSphere(latSegments: Int = 8, lonSegments: Int = 12): Mesh {
            val vertices = mutableListOf<Vector3>()
            val edges = mutableListOf<Pair<Int, Int>>()

            for (lat in 0..latSegments) {
                val theta = lat * PI_F / latSegments
                val sinTheta = sin(theta)
                val cosTheta = cos(theta)

                for (lon in 0 until lonSegments) {
                    val phi = lon * 2f * PI_F / lonSegments
                    val sinPhi = sin(phi)
                    val cosPhi = cos(phi)

                    val x = sinTheta * cosPhi
                    val y = cosTheta
                    val z = sinTheta * sinPhi
                    vertices.add(Vector3(x, y, z))
                }
            }

            for (lat in 0..latSegments) {
                for (lon in 0 until lonSegments) {
                    val current = lat * lonSegments + lon
                    val nextLon = lat * lonSegments + (lon + 1) % lonSegments
                    edges.add(Pair(current, nextLon))

                    if (lat < latSegments) {
                        val nextLat = (lat + 1) * lonSegments + lon
                        edges.add(Pair(current, nextLat))
                    }
                }
            }
            return Mesh(vertices, edges)
        }

        fun createDoubleRings(): Mesh {
            val vertices = mutableListOf<Vector3>()
            val edges = mutableListOf<Pair<Int, Int>>()
            val segments = 24

            val ring1Start = vertices.size
            for (i in 0 until segments) {
                val angle = i * 2f * PI_F / segments
                vertices.add(Vector3(cos(angle), sin(angle), 0f))
                edges.add(Pair(ring1Start + i, ring1Start + (i + 1) % segments))
            }

            val ring2Start = vertices.size
            for (i in 0 until segments) {
                val angle = i * 2f * PI_F / segments
                vertices.add(Vector3(0f, cos(angle), sin(angle)))
                edges.add(Pair(ring2Start + i, ring2Start + (i + 1) % segments))
            }

            val ring3Start = vertices.size
            for (i in 0 until segments) {
                val angle = i * 2f * PI_F / segments
                vertices.add(Vector3(cos(angle), 0f, sin(angle)))
                edges.add(Pair(ring3Start + i, ring3Start + (i + 1) % segments))
            }

            return Mesh(vertices, edges)
        }

        fun createStar(): Mesh {
            val rawVertices = listOf(
                Vector3(-1f, -1f, -1f), Vector3(-1f, 1f, 1f), Vector3(1f, -1f, 1f), Vector3(1f, 1f, -1f),
                Vector3(1f, 1f, 1f), Vector3(1f, -1f, -1f), Vector3(-1f, 1f, -1f), Vector3(-1f, -1f, 1f)
            ).map { v ->
                val len = sqrt(v.x * v.x + v.y * v.y + v.z * v.z)
                Vector3(v.x / len, v.y / len, v.z / len)
            }

            val edges = mutableListOf<Pair<Int, Int>>()
            edges.add(Pair(0, 1)); edges.add(Pair(0, 2)); edges.add(Pair(0, 3))
            edges.add(Pair(1, 2)); edges.add(Pair(1, 3)); edges.add(Pair(2, 3))

            edges.add(Pair(4, 5)); edges.add(Pair(4, 6)); edges.add(Pair(4, 7))
            edges.add(Pair(5, 6)); edges.add(Pair(5, 7)); edges.add(Pair(6, 7))

            edges.add(Pair(0, 5)); edges.add(Pair(1, 6)); edges.add(Pair(2, 7)); edges.add(Pair(3, 4))

            return Mesh(rawVertices, edges)
        }

        fun createFunnel(): Mesh {
            val vertices = mutableListOf<Vector3>()
            val edges = mutableListOf<Pair<Int, Int>>()
            val turns = 4
            val pointsPerTurn = 16
            val totalPoints = turns * pointsPerTurn

            for (i in 0..totalPoints) {
                val t = i.toFloat() / totalPoints
                val angle = t * turns * 2f * PI_F
                val radius = t * 1.2f + 0.15f
                val y = (t - 0.5f) * 2.0f

                vertices.add(Vector3(radius * cos(angle), y, radius * sin(angle)))
                if (i > 0) {
                    edges.add(Pair(i - 1, i))
                }
            }

            for (turn in 0 until turns) {
                for (p in 0 until pointsPerTurn) {
                    val idx1 = turn * pointsPerTurn + p
                    val idx2 = (turn + 1) * pointsPerTurn + p
                    if (idx2 <= totalPoints) {
                        edges.add(Pair(idx1, idx2))
                    }
                }
            }

            return Mesh(vertices, edges)
        }
    }
}

fun rotateX(v: Vector3, angle: Float): Vector3 {
    val cosA = cos(angle)
    val sinA = sin(angle)
    return Vector3(v.x, v.y * cosA - v.z * sinA, v.y * sinA + v.z * cosA)
}

fun rotateY(v: Vector3, angle: Float): Vector3 {
    val cosA = cos(angle)
    val sinA = sin(angle)
    return Vector3(v.x * cosA + v.z * sinA, v.y, -v.x * sinA + v.z * cosA)
}

fun rotateZ(v: Vector3, angle: Float): Vector3 {
    val cosA = cos(angle)
    val sinA = sin(angle)
    return Vector3(v.x * cosA - v.y * sinA, v.x * sinA + v.y * cosA, v.z)
}

// ==========================================
// WEATHER PRESETS & PARAMS
// ==========================================

enum class WeatherType(
    val title: String,
    val description: String,
    val condition: String,
    val defaultTemp: Float,
    val defaultWind: Float,
    val defaultHumidity: Float,
    val meshStyle: MeshStyle,
    val primaryColor: Color,
    val accentColor: Color,
    val cardBackground: Color,
    val skyColorStart: Color,
    val skyColorEnd: Color,
    val particleColor: Color
) {
    SUNNY(
        title = "Sunny",
        description = "Solar Plasma UV Grid",
        condition = "Clear & Warm",
        defaultTemp = 32f,
        defaultWind = 8f,
        defaultHumidity = 14f,
        meshStyle = MeshStyle.UV_SPHERE,
        primaryColor = Color(0xFFFFB300),
        accentColor = Color(0xFFFFD54F),
        cardBackground = Color(0x7F261B09),
        skyColorStart = Color(0xFF0F172A),
        skyColorEnd = Color(0xFF332207),
        particleColor = Color(0xFFFFE082)
    ),
    CLOUDY(
        title = "Cloudy",
        description = "Slate Clouds Polyhedron",
        condition = "Scattered Clouds",
        defaultTemp = 24f,
        defaultWind = 14f,
        defaultHumidity = 62f,
        meshStyle = MeshStyle.ICOSAHEDRON,
        primaryColor = Color(0xFF94A3B8),
        accentColor = Color(0xFFCBD5E1),
        cardBackground = Color(0x991E293B),
        skyColorStart = Color(0xFF0F172A),
        skyColorEnd = Color(0xFF1E283A),
        particleColor = Color(0xFF94A3B8)
    ),
    RAINY(
        title = "Rainy",
        description = "Cyan Storm Polyhedron",
        condition = "Heavy Storm Warning",
        defaultTemp = 15f,
        defaultWind = 46f,
        defaultHumidity = 95f,
        meshStyle = MeshStyle.ICOSAHEDRON,
        primaryColor = Color(0xFF0284C7),
        accentColor = Color(0xFF38BDF8),
        cardBackground = Color(0xAA081125),
        skyColorStart = Color(0xFF050B18),
        skyColorEnd = Color(0xFF0B1F38),
        particleColor = Color(0xFF38BDF8)
    ),
    SNOWY(
        title = "Snowy",
        description = "Icy Snowflake Star Polyhedron",
        condition = "Blizzard Advisory",
        defaultTemp = -4f,
        defaultWind = 32f,
        defaultHumidity = 85f,
        meshStyle = MeshStyle.STAR,
        primaryColor = Color(0xFFE0F7FA),
        accentColor = Color(0xFF80DEEA),
        cardBackground = Color(0x9910242B),
        skyColorStart = Color(0xFF0B121A),
        skyColorEnd = Color(0xFF152A36),
        particleColor = Color(0xFFE0F7FA)
    ),
    WINDY(
        title = "Windy",
        description = "Teal Gyroscope Rings",
        condition = "High Wind Watch",
        defaultTemp = 18f,
        defaultWind = 65f,
        defaultHumidity = 40f,
        meshStyle = MeshStyle.DOUBLE_RING,
        primaryColor = Color(0xFF0D9488),
        accentColor = Color(0xFF2DD4BF),
        cardBackground = Color(0x99081B1A),
        skyColorStart = Color(0xFF080F1B),
        skyColorEnd = Color(0xFF0C2B29),
        particleColor = Color(0xFF2DD4BF)
    ),
    TORNADO(
        title = "Tornado",
        description = "High Speed Conical Spiral",
        condition = "Severe Tornado Threat",
        defaultTemp = 23f,
        defaultWind = 115f,
        defaultHumidity = 92f,
        meshStyle = MeshStyle.FUNNEL,
        primaryColor = Color(0xFFEA580C),
        accentColor = Color(0xFFF97316),
        cardBackground = Color(0xAA241408),
        skyColorStart = Color(0xFF060914),
        skyColorEnd = Color(0xFF241002),
        particleColor = Color(0xFFF97316)
    )
}

// ==========================================
// PARTICLE EFFECT SYSTEM
// ==========================================

data class WeatherParticle(
    var x: Float, // fractional screen 0f..1f
    var y: Float, // fractional screen 0f..1f
    val speedX: Float,
    val speedY: Float,
    val size: Float,
    val alpha: Float,
    val isSpiraling: Boolean = false,
    val radius: Float = 0f,
    val theta: Float = 0f,
    val speedRadius: Float = 0f,
    val speedTheta: Float = 0f
)

fun generateParticles(type: WeatherType, count: Int): List<WeatherParticle> {
    val r = java.util.Random()
    return List(count) {
        val isSwirl = type == WeatherType.WINDY || type == WeatherType.TORNADO
        if (isSwirl) {
            val initialRadius = r.nextFloat() * 0.5f + 0.05f
            val initialTheta = r.nextFloat() * 2f * PI_F
            WeatherParticle(
                x = 0.5f + initialRadius * cos(initialTheta),
                y = 0.5f + initialRadius * sin(initialTheta),
                speedX = 0f,
                speedY = 0f,
                size = r.nextFloat() * 2.5f + 1f,
                alpha = r.nextFloat() * 0.7f + 0.3f,
                isSpiraling = true,
                radius = initialRadius,
                theta = initialTheta,
                speedRadius = (r.nextFloat() * 0.05f + 0.02f) * (if (r.nextBoolean()) 1 else -1),
                speedTheta = r.nextFloat() * 1.5f + 0.5f
            )
        } else {
            WeatherParticle(
                x = r.nextFloat(),
                y = r.nextFloat(),
                speedX = if (type == WeatherType.RAINY) -0.05f else (r.nextFloat() * 0.04f - 0.02f),
                speedY = when (type) {
                    WeatherType.SUNNY -> -(r.nextFloat() * 0.03f + 0.01f) // rising warm flares
                    WeatherType.RAINY -> r.nextFloat() * 0.4f + 0.4f // rapid heavy rain drops
                    WeatherType.SNOWY -> r.nextFloat() * 0.05f + 0.05f // slow falling snow flakes
                    else -> r.nextFloat() * 0.02f - 0.01f
                },
                size = when (type) {
                    WeatherType.RAINY -> r.nextFloat() * 1.5f + 1f
                    WeatherType.SNOWY -> r.nextFloat() * 4f + 2f
                    else -> r.nextFloat() * 3f + 1.5f
                },
                alpha = r.nextFloat() * 0.6f + 0.3f
            )
        }
    }
}

// Helper to interpolate colors for temperature slider feedback
fun getDynamicColor(baseColor: Color, temp: Float): Color {
    return if (temp < 0f) {
        val ratio = (-temp / 40f).coerceIn(0f, 1f)
        Color(
            red = (1f - ratio) * baseColor.red + ratio * 0.5f,
            green = (1f - ratio) * baseColor.green + ratio * 0.9f,
            blue = (1f - ratio) * baseColor.blue + ratio * 1.0f,
            alpha = baseColor.alpha
        )
    } else if (temp > 25f) {
        val ratio = ((temp - 25f) / 25f).coerceIn(0f, 1f)
        Color(
            red = (1f - ratio) * baseColor.red + ratio * 1.0f,
            green = (1f - ratio) * baseColor.green + ratio * 0.35f,
            blue = (1f - ratio) * baseColor.blue + ratio * 0.1f,
            alpha = baseColor.alpha
        )
    } else {
        baseColor
    }
}

// ==========================================
// VIEW MODEL FOR STATE MANAGEMENT
// ==========================================

class WeatherSimulationViewModel : ViewModel() {
    private val _currentPreset = MutableStateFlow(WeatherType.CLOUDY)
    val currentPreset: StateFlow<WeatherType> = _currentPreset.asStateFlow()

    private val _cityName = MutableStateFlow("Simulated Location")
    val cityName: StateFlow<String> = _cityName.asStateFlow()

    private val _temperature = MutableStateFlow(24f)
    val temperature: StateFlow<Float> = _temperature.asStateFlow()

    private val _windSpeed = MutableStateFlow(14f)
    val windSpeed: StateFlow<Float> = _windSpeed.asStateFlow()

    private val _humidity = MutableStateFlow(62f)
    val humidity: StateFlow<Float> = _humidity.asStateFlow()

    private val _isCelsius = MutableStateFlow(true)
    val isCelsius: StateFlow<Boolean> = _isCelsius.asStateFlow()

    init {
        selectPreset(WeatherType.CLOUDY)
    }

    fun selectPreset(preset: WeatherType) {
        _currentPreset.value = preset
        _temperature.value = preset.defaultTemp
        _windSpeed.value = preset.defaultWind
        _humidity.value = preset.defaultHumidity
    }

    fun updateTemperature(temp: Float) {
        _temperature.value = temp
    }

    fun updateWindSpeed(wind: Float) {
        _windSpeed.value = wind
    }

    fun updateHumidity(hum: Float) {
        _humidity.value = hum
    }

    fun toggleTemperatureUnit() {
        _isCelsius.update { !it }
    }

    fun setCustomCity(city: String) {
        val trimmed = city.trim()
        if (trimmed.isEmpty()) return
        
        _cityName.value = trimmed

        val hash = trimmed.lowercase().hashCode().absoluteValue
        val presets = WeatherType.values()
        val selectedType = presets[hash % presets.size]

        val tempOffset = (hash % 11) - 5
        val windOffset = (hash % 15) - 7
        val humOffset = (hash % 21) - 10

        val finalTemp = (selectedType.defaultTemp + tempOffset).coerceIn(-40f, 50f)
        val finalWind = (selectedType.defaultWind + windOffset).coerceIn(0f, 130f)
        val finalHum = (selectedType.defaultHumidity + humOffset).coerceIn(0f, 100f)

        _currentPreset.value = selectedType
        _temperature.value = finalTemp
        _windSpeed.value = finalWind
        _humidity.value = finalHum
    }

    fun randomize() {
        val locations = listOf(
            "Reykjavik, Iceland", "San Francisco, USA", "London, UK", "Sahara Desert",
            "Siberia, Russia", "Tokyo, Japan", "Sydney, Australia", "Amazon Rainforest",
            "Cairo, Egypt", "Singapore", "Mumbai, India", "Miami, Florida"
        )
        val randomCity = locations.random()
        setCustomCity(randomCity)
    }
}

// ==========================================
// MAIN ACTIVITY & UI COMPOSE
// ==========================================

class MainActivity : ComponentActivity() {
    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        enableEdgeToEdge()
        setContent {
            MyApplicationTheme {
                Scaffold(
                    modifier = Modifier.fillMaxSize()
                ) { innerPadding ->
                    WeatherAppContent(
                        modifier = Modifier.padding(innerPadding)
                    )
                }
            }
        }
    }
}

@OptIn(ExperimentalMaterial3Api::class)
@Composable
fun WeatherAppContent(
    modifier: Modifier = Modifier,
    viewModel: WeatherSimulationViewModel = viewModel()
) {
    val currentPreset by viewModel.currentPreset.collectAsStateWithLifecycle()
    val cityName by viewModel.cityName.collectAsStateWithLifecycle()
    val temperature by viewModel.temperature.collectAsStateWithLifecycle()
    val windSpeed by viewModel.windSpeed.collectAsStateWithLifecycle()
    val humidity by viewModel.humidity.collectAsStateWithLifecycle()
    val isCelsius by viewModel.isCelsius.collectAsStateWithLifecycle()

    var searchQuery by remember { mutableStateOf("") }
    val focusManager = LocalFocusManager.current
    val keyboardController = LocalSoftwareKeyboardController.current

    val infiniteTransition = rememberInfiniteTransition(label = "3DSpin")
    val pulseAlpha by infiniteTransition.animateFloat(
        initialValue = 0.4f,
        targetValue = 1f,
        animationSpec = infiniteRepeatable(
            animation = tween(1000, easing = FastOutSlowInEasing),
            repeatMode = RepeatMode.Reverse
        ),
        label = "pulseAlpha"
    )
    val rotationTime by infiniteTransition.animateFloat(
        initialValue = 0f,
        targetValue = 2f * PI_F,
        animationSpec = infiniteRepeatable(
            animation = tween(12000, easing = LinearEasing),
            repeatMode = RepeatMode.Restart
        ),
        label = "rotation"
    )

    val rotationMultiplier = 0.3f + (windSpeed / 30f)
    val rotX = rotationTime * 0.25f * rotationMultiplier
    val rotY = rotationTime * 0.35f * rotationMultiplier

    val baseMesh = remember(currentPreset.meshStyle) {
        when (currentPreset.meshStyle) {
            MeshStyle.ICOSAHEDRON -> Mesh.createIcosahedron()
            MeshStyle.UV_SPHERE -> Mesh.createUVSphere()
            MeshStyle.DOUBLE_RING -> Mesh.createDoubleRings()
            MeshStyle.STAR -> Mesh.createStar()
            MeshStyle.FUNNEL -> Mesh.createFunnel()
        }
    }

    val dynamicMeshColor = getDynamicColor(currentPreset.primaryColor, temperature)
    val dynamicAccentColor = getDynamicColor(currentPreset.accentColor, temperature)

    val pulseFactor = 1.0f + sin(rotationTime * 1.5f) * 0.08f

    val transformedVertices = remember(baseMesh, rotX, rotY, pulseFactor) {
        baseMesh.vertices.map { v ->
            val pulsedV = Vector3(v.x * pulseFactor, v.y * pulseFactor, v.z * pulseFactor)
            val rotated = rotateY(rotateX(pulsedV, rotX), rotY)
            rotated
        }
    }

    var particles by remember(currentPreset) {
        mutableStateOf(generateParticles(currentPreset, 55))
    }

    LaunchedEffect(currentPreset, windSpeed) {
        var lastTime = withFrameMillis { it }
        while (true) {
            withFrameMillis { frameTime ->
                val delta = (frameTime - lastTime) / 1000f
                lastTime = frameTime

                particles = particles.map { p ->
                    if (p.isSpiraling) {
                        val speedFactor = 1.0f + windSpeed / 25f
                        val newTheta = p.theta + p.speedTheta * delta * speedFactor
                        val newRadius = p.radius + p.speedRadius * delta * (speedFactor * 0.2f)
                        
                        val wrappedRadius = if (newRadius > 0.8f) 0.05f else if (newRadius < 0.01f) 0.8f else newRadius
                        WeatherParticle(
                            x = 0.5f + wrappedRadius * cos(newTheta),
                            y = 0.5f + wrappedRadius * sin(newTheta),
                            speedX = 0f,
                            speedY = 0f,
                            size = p.size,
                            alpha = p.alpha,
                            isSpiraling = true,
                            radius = wrappedRadius,
                            theta = newTheta,
                            speedRadius = p.speedRadius,
                            speedTheta = p.speedTheta
                        )
                    } else {
                        val windVelocityX = (windSpeed / 120f) * 0.15f
                        val windFactorY = 1.0f + (windSpeed / 40f)

                        val newX = p.x + (p.speedX + (if (currentPreset == WeatherType.RAINY) -windVelocityX else windVelocityX)) * delta
                        val newY = p.y + p.speedY * delta * windFactorY

                        val wrappedX = if (newX > 1.05f) -0.05f else if (newX < -0.05f) 1.05f else newX
                        val wrappedY = if (newY > 1.05f) -0.05f else if (newY < -0.05f) 1.05f else newY

                        p.copy(x = wrappedX, y = wrappedY)
                    }
                }
            }
        }
    }

    Box(
        modifier = modifier
            .fillMaxSize()
            .background(Color(0xFF0A0F1E))
            .pointerInput(Unit) {
                detectTapGestures(onTap = {
                    focusManager.clearFocus()
                    keyboardController?.hide()
                })
            }
    ) {
        // Top-Left Blue Glow
        Box(
            modifier = Modifier
                .offset(x = (-100).dp, y = (-100).dp)
                .size(300.dp)
                .background(Color(0x2B2563EB), CircleShape)
                .blur(80.dp)
        )
        // Middle-Right Indigo Glow
        Box(
            modifier = Modifier
                .align(Alignment.CenterEnd)
                .offset(x = 100.dp, y = (-100).dp)
                .size(320.dp)
                .background(Color(0x1F6366F1), CircleShape)
                .blur(100.dp)
        )
        // Bottom-Left Cyan Glow
        Box(
            modifier = Modifier
                .align(Alignment.BottomStart)
                .offset(x = (-80).dp, y = 100.dp)
                .size(280.dp)
                .background(Color(0x1F22D3EE), CircleShape)
                .blur(90.dp)
        )
        
        // Ambient dynamic preset sky tint
        Box(
            modifier = Modifier
                .fillMaxSize()
                .background(
                    brush = Brush.verticalGradient(
                        colors = listOf(
                            currentPreset.skyColorStart.copy(alpha = 0.35f),
                            currentPreset.skyColorEnd.copy(alpha = 0.15f)
                        )
                    )
                )
        )
        Canvas(
            modifier = Modifier
                .fillMaxSize()
                .testTag("weather_3d_canvas")
        ) {
            val width = size.width
            val height = size.height
            val centerX = width / 2f
            val centerY = height / 3f

            val scaleUnit = min(width, height)
            val ringRadius1 = scaleUnit * 0.22f
            val ringRadius2 = scaleUnit * 0.35f
            
            drawCircle(
                color = currentPreset.primaryColor.copy(alpha = 0.08f),
                radius = ringRadius1,
                center = Offset(centerX, centerY),
                style = Stroke(width = 1.dp.toPx())
            )
            drawCircle(
                color = currentPreset.primaryColor.copy(alpha = 0.04f),
                radius = ringRadius2,
                center = Offset(centerX, centerY),
                style = Stroke(width = 1.dp.toPx())
            )
            
            drawLine(
                color = currentPreset.primaryColor.copy(alpha = 0.05f),
                start = Offset(centerX - ringRadius2 - 20, centerY),
                end = Offset(centerX + ringRadius2 + 20, centerY),
                strokeWidth = 1.dp.toPx()
            )
            drawLine(
                color = currentPreset.primaryColor.copy(alpha = 0.05f),
                start = Offset(centerX, centerY - ringRadius2 - 20),
                end = Offset(centerX, centerY + ringRadius2 + 20),
                strokeWidth = 1.dp.toPx()
            )

            particles.forEach { p ->
                val pX = p.x * width
                val pY = p.y * height
                
                if (currentPreset == WeatherType.RAINY) {
                    val windAngleOffset = (windSpeed / 120f) * 20f
                    drawLine(
                        color = currentPreset.particleColor.copy(alpha = p.alpha * (0.2f + humidity / 150f)),
                        start = Offset(pX, pY),
                        end = Offset(pX - windAngleOffset, pY + p.size * 6f),
                        strokeWidth = (p.size * 0.6f).dp.toPx()
                    )
                } else {
                    drawCircle(
                        color = currentPreset.particleColor.copy(alpha = p.alpha * (0.3f + humidity / 200f)),
                        radius = p.size.dp.toPx(),
                        center = Offset(pX, pY)
                    )
                }
            }

            val focalLength = scaleUnit * 0.38f
            val cameraDistance = 3.0f

            val projectedPoints = transformedVertices.map { v ->
                val x2d = centerX + v.x * focalLength / (cameraDistance + v.z)
                val y2d = centerY + v.y * focalLength / (cameraDistance + v.z)
                Offset(x2d, y2d)
            }

            val lineThickness = (1.5f + (humidity / 100f) * 1.5f).dp.toPx()
            val lineOpacity = (0.25f + (humidity / 100f) * 0.35f).coerceIn(0.1f, 0.9f)

            baseMesh.edges.forEach { edge ->
                if (edge.first < projectedPoints.size && edge.second < projectedPoints.size) {
                    val p1 = projectedPoints[edge.first]
                    val p2 = projectedPoints[edge.second]
                    drawLine(
                        color = dynamicMeshColor.copy(alpha = lineOpacity),
                        start = p1,
                        end = p2,
                        strokeWidth = lineThickness
                    )
                }
            }

            projectedPoints.forEach { pt ->
                drawCircle(
                    color = dynamicAccentColor,
                    radius = (3.5f + (humidity / 100f) * 1.5f).dp.toPx(),
                    center = pt
                )
                drawCircle(
                    color = dynamicAccentColor.copy(alpha = 0.3f),
                    radius = (7f + (humidity / 100f) * 3f).dp.toPx(),
                    center = pt,
                    style = Stroke(width = 1.dp.toPx())
                )
            }
        }

        Column(
            modifier = Modifier
                .fillMaxSize()
                .verticalScroll(rememberScrollState())
                .padding(horizontal = 20.dp, vertical = 24.dp),
            horizontalAlignment = Alignment.CenterHorizontally,
            verticalArrangement = Arrangement.spacedBy(16.dp)
        ) {
            Row(
                modifier = Modifier
                    .fillMaxWidth()
                    .padding(vertical = 12.dp),
                verticalAlignment = Alignment.Top,
                horizontalArrangement = Arrangement.SpaceBetween
            ) {
                Column {
                    Row(
                        verticalAlignment = Alignment.CenterVertically,
                        horizontalArrangement = Arrangement.spacedBy(6.dp)
                    ) {
                        Box(
                            modifier = Modifier
                                .size(6.dp)
                                .clip(CircleShape)
                                .background(Color(0xFF60A5FA).copy(alpha = pulseAlpha))
                        )
                        Text(
                            text = "LIVE NOW",
                            color = Color(0xFF60A5FA),
                            fontSize = 10.sp,
                            fontWeight = FontWeight.Bold,
                            letterSpacing = 2.sp
                        )
                    }
                    Spacer(modifier = Modifier.height(4.dp))
                    Text(
                        text = cityName,
                        color = Color.White,
                        fontSize = 24.sp,
                        fontWeight = FontWeight.SemiBold,
                        letterSpacing = (-0.5).sp
                    )
                    Text(
                        text = "Tuesday, 23 June",
                        color = Color.White.copy(alpha = 0.5f),
                        fontSize = 13.sp,
                        fontWeight = FontWeight.Normal
                    )
                }

                Box(
                    modifier = Modifier
                        .size(40.dp)
                        .clip(CircleShape)
                        .background(Color.White.copy(alpha = 0.05f))
                        .border(1.dp, Color.White.copy(alpha = 0.1f), CircleShape)
                        .clickable { viewModel.randomize() }
                        .testTag("randomize_button"),
                    contentAlignment = Alignment.Center
                ) {
                    Column(
                        verticalArrangement = Arrangement.spacedBy(3.dp),
                        horizontalAlignment = Alignment.CenterHorizontally
                    ) {
                        Box(modifier = Modifier.size(3.5.dp).clip(CircleShape).background(Color.White))
                        Box(modifier = Modifier.size(3.5.dp).clip(CircleShape).background(Color.White))
                        Box(modifier = Modifier.size(3.5.dp).clip(CircleShape).background(Color.White))
                    }
                }
            }

            Spacer(modifier = Modifier.height(28.dp))

            // ==========================================
            // IMMERSIVE WEATHER VIEWPORT & PARAMS
            // ==========================================
            val tempFahrenheit = (temperature * 1.8f) + 32f
            val tempDisp = if (isCelsius) {
                "${temperature.roundToInt()}°"
            } else {
                "${tempFahrenheit.roundToInt()}°"
            }

            val feelsLikeC = temperature + (humidity * 0.04f) - (windSpeed * 0.03f)
            val highC = temperature + 4f
            val lowC = temperature - 5f

            val feelsLikeDisp = if (isCelsius) {
                "${feelsLikeC.roundToInt()}°C"
            } else {
                "${((feelsLikeC * 1.8f) + 32f).roundToInt()}°F"
            }

            val highDisp = if (isCelsius) {
                "${highC.roundToInt()}°"
            } else {
                "${((highC * 1.8f) + 32f).roundToInt()}°"
            }

            val lowDisp = if (isCelsius) {
                "${lowC.roundToInt()}°"
            } else {
                "${((lowC * 1.8f) + 32f).roundToInt()}°"
            }

            // Central concentric orb viewport
            Box(
                modifier = Modifier
                    .size(280.dp)
                    .testTag("weather_central_viewport"),
                contentAlignment = Alignment.Center
            ) {
                // 1. Radial backdrop glow behind the circle
                Box(
                    modifier = Modifier
                        .size(240.dp)
                        .background(
                            brush = Brush.radialGradient(
                                colors = listOf(
                                    currentPreset.primaryColor.copy(alpha = 0.35f),
                                    currentPreset.accentColor.copy(alpha = 0.15f),
                                    Color.Transparent
                                )
                            ),
                            shape = CircleShape
                        )
                        .blur(30.dp)
                )

                // 2. Yellow glow top-right
                Box(
                    modifier = Modifier
                        .size(60.dp)
                        .offset(x = 70.dp, y = (-70).dp)
                        .background(Color(0x33FBBF24), CircleShape)
                        .blur(20.dp)
                )

                // 3. Blue/cyan mist glow bottom-left
                Box(
                    modifier = Modifier
                        .size(80.dp)
                        .offset(x = (-80).dp, y = 60.dp)
                        .background(Color(0x2293C5FD), CircleShape)
                        .blur(16.dp)
                )

                // 4. Concentric outer ring: border
                Box(
                    modifier = Modifier
                        .size(192.dp)
                        .border(2.dp, Color.White.copy(alpha = 0.10f), CircleShape),
                    contentAlignment = Alignment.Center
                ) {
                    // 5. Inner glass circle
                    Box(
                        modifier = Modifier
                            .size(160.dp)
                            .clip(CircleShape)
                            .background(
                                brush = Brush.linearGradient(
                                    colors = listOf(
                                        Color(0xFF60A5FA).copy(alpha = 0.20f),
                                        Color(0xFF312E81).copy(alpha = 0.40f)
                                    )
                                )
                            )
                            .border(
                                width = 1.dp,
                                color = Color.White.copy(alpha = 0.20f),
                                shape = CircleShape
                            )
                            .clickable(
                                interactionSource = remember { MutableInteractionSource() },
                                indication = null,
                                onClick = { viewModel.toggleTemperatureUnit() }
                            )
                            .padding(16.dp),
                        contentAlignment = Alignment.Center
                    ) {
                        Column(
                            horizontalAlignment = Alignment.CenterHorizontally,
                            verticalArrangement = Arrangement.Center
                        ) {
                            Text(
                                text = tempDisp,
                                color = Color.White,
                                fontSize = 58.sp,
                                fontWeight = FontWeight.Light,
                                letterSpacing = (-2).sp
                            )
                            Spacer(modifier = Modifier.height(2.dp))
                            Text(
                                text = currentPreset.condition.uppercase(),
                                color = Color.White.copy(alpha = 0.70f),
                                fontSize = 11.sp,
                                fontWeight = FontWeight.Bold,
                                letterSpacing = 1.5.sp,
                                textAlign = TextAlign.Center,
                                maxLines = 1,
                                overflow = TextOverflow.Ellipsis
                            )
                        }
                    }
                }
            }

            // Temperature feels like / high-low subtexts
            Column(
                horizontalAlignment = Alignment.CenterHorizontally,
                modifier = Modifier.padding(bottom = 8.dp)
            ) {
                Text(
                    text = "Feels like $feelsLikeDisp",
                    color = Color(0xFF93C5FD),
                    fontSize = 14.sp,
                    fontWeight = FontWeight.Medium
                )
                Spacer(modifier = Modifier.height(2.dp))
                Text(
                    text = "High $highDisp • Low $lowDisp",
                    color = Color.White.copy(alpha = 0.40f),
                    fontSize = 12.sp,
                    fontWeight = FontWeight.Normal
                )
            }

            // Glassmorphic Parameters Footer Card
            Box(
                modifier = Modifier
                    .fillMaxWidth()
                    .clip(RoundedCornerShape(32.dp))
                    .background(Color.White.copy(alpha = 0.05f))
                    .border(
                        width = 1.dp,
                        color = Color.White.copy(alpha = 0.10f),
                        shape = RoundedCornerShape(32.dp)
                    )
                    .padding(vertical = 20.dp, horizontal = 16.dp)
            ) {
                Row(
                    modifier = Modifier.fillMaxWidth(),
                    horizontalArrangement = Arrangement.SpaceEvenly,
                    verticalAlignment = Alignment.CenterVertically
                ) {
                    // Col 1: Humidity
                    Column(
                        horizontalAlignment = Alignment.CenterHorizontally,
                        modifier = Modifier.weight(1f)
                    ) {
                        Text(
                            text = "HUMIDITY",
                            color = Color.White.copy(alpha = 0.4f),
                            fontSize = 10.sp,
                            fontWeight = FontWeight.Bold,
                            letterSpacing = 1.sp
                        )
                        Spacer(modifier = Modifier.height(4.dp))
                        Text(
                            text = "${humidity.roundToInt()}%",
                            color = Color.White,
                            fontSize = 18.sp,
                            fontWeight = FontWeight.Medium
                        )
                    }

                    // Divider
                    Box(
                        modifier = Modifier
                            .width(1.dp)
                            .height(24.dp)
                            .background(Color.White.copy(alpha = 0.1f))
                    )

                    // Col 2: Wind
                    Column(
                        horizontalAlignment = Alignment.CenterHorizontally,
                        modifier = Modifier.weight(1f)
                    ) {
                        Text(
                            text = "WIND",
                            color = Color.White.copy(alpha = 0.4f),
                            fontSize = 10.sp,
                            fontWeight = FontWeight.Bold,
                            letterSpacing = 1.sp
                        )
                        Spacer(modifier = Modifier.height(4.dp))
                        Text(
                            text = "${windSpeed.roundToInt()} km/h",
                            color = Color.White,
                            fontSize = 18.sp,
                            fontWeight = FontWeight.Medium
                        )
                    }

                    // Divider
                    Box(
                        modifier = Modifier
                            .width(1.dp)
                            .height(24.dp)
                            .background(Color.White.copy(alpha = 0.1f))
                    )

                    // Col 3: UV Index
                    val uvIndex = (temperature / 8f).coerceIn(1f, 11f).roundToInt()
                    Column(
                        horizontalAlignment = Alignment.CenterHorizontally,
                        modifier = Modifier.weight(1f)
                    ) {
                        Text(
                            text = "UV INDEX",
                            color = Color.White.copy(alpha = 0.4f),
                            fontSize = 10.sp,
                            fontWeight = FontWeight.Bold,
                            letterSpacing = 1.sp
                        )
                        Spacer(modifier = Modifier.height(4.dp))
                        Text(
                            text = "$uvIndex",
                            color = Color.White,
                            fontSize = 18.sp,
                            fontWeight = FontWeight.Medium
                        )
                    }
                }
            }

            // ==========================================
            // WEATHER LAB INTERACTIVE CONTROLS
            // ==========================================
            Box(
                modifier = Modifier
                    .fillMaxWidth()
                    .clip(RoundedCornerShape(28.dp))
                    .background(Color.White.copy(alpha = 0.05f))
                    .border(
                        width = 1.dp,
                        color = Color.White.copy(alpha = 0.10f),
                        shape = RoundedCornerShape(28.dp)
                    )
                    .padding(20.dp)
            ) {
                Column(
                    modifier = Modifier.fillMaxWidth(),
                    verticalArrangement = Arrangement.spacedBy(16.dp)
                ) {
                    Row(
                        modifier = Modifier.fillMaxWidth(),
                        horizontalArrangement = Arrangement.SpaceBetween,
                        verticalAlignment = Alignment.CenterVertically
                    ) {
                        Row(
                            verticalAlignment = Alignment.CenterVertically,
                            horizontalArrangement = Arrangement.spacedBy(8.dp)
                        ) {
                            Icon(
                                imageVector = Icons.Rounded.Science,
                                contentDescription = "Lab Controls",
                                tint = currentPreset.primaryColor,
                                modifier = Modifier.size(20.dp)
                            )
                            Text(
                                text = "WEATHER SIMULATION LAB",
                                color = Color.White,
                                fontSize = 12.sp,
                                fontWeight = FontWeight.Bold,
                                letterSpacing = 0.8.sp
                            )
                        }
                        
                        IconButton(
                            onClick = { viewModel.randomize() },
                            modifier = Modifier
                                .size(28.dp)
                                .background(Color.White.copy(alpha = 0.08f), CircleShape)
                                .testTag("randomize_button")
                        ) {
                            Icon(
                                imageVector = Icons.Rounded.Casino,
                                contentDescription = "Randomize Location",
                                tint = currentPreset.primaryColor,
                                modifier = Modifier.size(16.dp)
                            )
                        }
                    }

                    OutlinedTextField(
                        value = searchQuery,
                        onValueChange = { searchQuery = it },
                        modifier = Modifier
                            .fillMaxWidth()
                            .testTag("city_search_input"),
                        placeholder = {
                            Text(
                                text = "Type any city (e.g. Tokyo, Miami)...",
                                fontSize = 13.sp,
                                color = Color.White.copy(alpha = 0.4f)
                            )
                        },
                        leadingIcon = {
                            Icon(
                                imageVector = Icons.Default.Search,
                                contentDescription = "Search icon",
                                tint = currentPreset.primaryColor
                            )
                        },
                        trailingIcon = {
                            if (searchQuery.isNotEmpty()) {
                                IconButton(onClick = { searchQuery = "" }) {
                                    Icon(
                                        imageVector = Icons.Default.Close,
                                        contentDescription = "Clear search",
                                        tint = Color.White.copy(alpha = 0.6f)
                                    )
                                }
                            }
                        },
                        singleLine = true,
                        shape = RoundedCornerShape(16.dp),
                        colors = OutlinedTextFieldDefaults.colors(
                            focusedTextColor = Color.White,
                            unfocusedTextColor = Color.White,
                            focusedBorderColor = currentPreset.primaryColor,
                            unfocusedBorderColor = Color.White.copy(alpha = 0.15f),
                            focusedContainerColor = Color.White.copy(alpha = 0.04f),
                            unfocusedContainerColor = Color.White.copy(alpha = 0.02f)
                        ),
                        keyboardOptions = KeyboardOptions(imeAction = ImeAction.Search),
                        keyboardActions = KeyboardActions(onSearch = {
                            if (searchQuery.isNotBlank()) {
                                viewModel.setCustomCity(searchQuery)
                                focusManager.clearFocus()
                                keyboardController?.hide()
                            }
                        })
                    )

                    Column(verticalArrangement = Arrangement.spacedBy(8.dp)) {
                        Text(
                            text = "ENVIRONMENT PRESETS",
                            color = Color.White.copy(alpha = 0.4f),
                            fontSize = 9.sp,
                            fontWeight = FontWeight.Bold,
                            letterSpacing = 0.5.sp
                        )

                        Row(
                            modifier = Modifier
                                .fillMaxWidth()
                                .horizontalScroll(rememberScrollState()),
                            horizontalArrangement = Arrangement.spacedBy(8.dp)
                        ) {
                            WeatherType.values().forEach { preset ->
                                val isSelected = currentPreset == preset
                                val icon = when (preset) {
                                    WeatherType.SUNNY -> Icons.Rounded.WbSunny
                                    WeatherType.CLOUDY -> Icons.Rounded.Cloud
                                    WeatherType.RAINY -> Icons.Rounded.Umbrella
                                    WeatherType.SNOWY -> Icons.Rounded.SevereCold
                                    WeatherType.WINDY -> Icons.Rounded.Air
                                    WeatherType.TORNADO -> Icons.Rounded.Tornado
                                }

                                Surface(
                                    modifier = Modifier
                                        .clickable { viewModel.selectPreset(preset) }
                                        .testTag("preset_${preset.name.lowercase()}"),
                                    shape = RoundedCornerShape(12.dp),
                                    color = if (isSelected) preset.primaryColor.copy(alpha = 0.2f) else Color.White.copy(alpha = 0.05f),
                                    border = BorderStroke(
                                        width = 1.dp,
                                        color = if (isSelected) preset.primaryColor else Color.White.copy(alpha = 0.1f)
                                    )
                                ) {
                                    Row(
                                        modifier = Modifier.padding(horizontal = 12.dp, vertical = 8.dp),
                                        verticalAlignment = Alignment.CenterVertically,
                                        horizontalArrangement = Arrangement.spacedBy(6.dp)
                                    ) {
                                        Icon(
                                            imageVector = icon,
                                            contentDescription = preset.title,
                                            tint = if (isSelected) preset.primaryColor else Color.White.copy(alpha = 0.6f),
                                            modifier = Modifier.size(16.dp)
                                        )
                                        Text(
                                            text = preset.title,
                                            color = if (isSelected) Color.White else Color.White.copy(alpha = 0.7f),
                                            fontSize = 12.sp,
                                            fontWeight = if (isSelected) FontWeight.Bold else FontWeight.Medium
                                        )
                                    }
                                }
                            }
                        }
                    }

                    Column(verticalArrangement = Arrangement.spacedBy(12.dp)) {
                        Text(
                            text = "REAL-TIME OVERRIDES",
                            color = Color.White.copy(alpha = 0.4f),
                            fontSize = 9.sp,
                            fontWeight = FontWeight.Bold,
                            letterSpacing = 0.5.sp
                        )

                        // Temperature Slider
                        Column {
                            Row(
                                modifier = Modifier.fillMaxWidth(),
                                horizontalArrangement = Arrangement.SpaceBetween,
                                verticalAlignment = Alignment.CenterVertically
                            ) {
                                Row(
                                    verticalAlignment = Alignment.CenterVertically,
                                    horizontalArrangement = Arrangement.spacedBy(4.dp)
                                ) {
                                    Icon(
                                        imageVector = Icons.Rounded.Thermostat,
                                        contentDescription = "Temperature override",
                                        tint = currentPreset.primaryColor.copy(alpha = 0.7f),
                                        modifier = Modifier.size(14.dp)
                                    )
                                    Text(
                                        text = "Temp. Color Shift",
                                        color = Color.White.copy(alpha = 0.8f),
                                        fontSize = 11.sp,
                                        fontWeight = FontWeight.Medium
                                    )
                                }
                                Text(
                                    text = "${temperature.roundToInt()}°C",
                                    color = dynamicMeshColor,
                                    fontSize = 12.sp,
                                    fontWeight = FontWeight.Bold
                                )
                            }
                            Slider(
                                value = temperature,
                                onValueChange = { viewModel.updateTemperature(it) },
                                valueRange = -40f..50f,
                                colors = SliderDefaults.colors(
                                    thumbColor = dynamicMeshColor,
                                    activeTrackColor = dynamicMeshColor.copy(alpha = 0.8f),
                                    inactiveTrackColor = Color.White.copy(alpha = 0.1f)
                                ),
                                modifier = Modifier
                                    .height(32.dp)
                                    .testTag("temperature_slider")
                            )
                        }

                        // Wind Speed Slider
                        Column {
                            Row(
                                modifier = Modifier.fillMaxWidth(),
                                horizontalArrangement = Arrangement.SpaceBetween,
                                verticalAlignment = Alignment.CenterVertically
                            ) {
                                Row(
                                    verticalAlignment = Alignment.CenterVertically,
                                    horizontalArrangement = Arrangement.spacedBy(4.dp)
                                ) {
                                    Icon(
                                        imageVector = Icons.Rounded.Speed,
                                        contentDescription = "Wind speed override",
                                        tint = currentPreset.primaryColor.copy(alpha = 0.7f),
                                        modifier = Modifier.size(14.dp)
                                    )
                                    Text(
                                        text = "Wind Rotation Speed",
                                        color = Color.White.copy(alpha = 0.8f),
                                        fontSize = 11.sp,
                                        fontWeight = FontWeight.Medium
                                    )
                                }
                                Text(
                                    text = "${windSpeed.roundToInt()} km/h",
                                    color = currentPreset.primaryColor,
                                    fontSize = 12.sp,
                                    fontWeight = FontWeight.Bold
                                )
                            }
                            Slider(
                                value = windSpeed,
                                onValueChange = { viewModel.updateWindSpeed(it) },
                                valueRange = 0f..120f,
                                colors = SliderDefaults.colors(
                                    thumbColor = currentPreset.primaryColor,
                                    activeTrackColor = currentPreset.primaryColor.copy(alpha = 0.8f),
                                    inactiveTrackColor = Color.White.copy(alpha = 0.1f)
                                ),
                                modifier = Modifier
                                    .height(32.dp)
                                    .testTag("wind_speed_slider")
                            )
                        }

                        // Humidity Slider
                        Column {
                            Row(
                                modifier = Modifier.fillMaxWidth(),
                                horizontalArrangement = Arrangement.SpaceBetween,
                                verticalAlignment = Alignment.CenterVertically
                            ) {
                                Row(
                                    verticalAlignment = Alignment.CenterVertically,
                                    horizontalArrangement = Arrangement.spacedBy(4.dp)
                                ) {
                                    Icon(
                                        imageVector = Icons.Rounded.Opacity,
                                        contentDescription = "Humidity override",
                                        tint = currentPreset.primaryColor.copy(alpha = 0.7f),
                                        modifier = Modifier.size(14.dp)
                                    )
                                    Text(
                                        text = "Humidity Fog & Thickness",
                                        color = Color.White.copy(alpha = 0.8f),
                                        fontSize = 11.sp,
                                        fontWeight = FontWeight.Medium
                                    )
                                }
                                Text(
                                    text = "${humidity.roundToInt()}%",
                                    color = currentPreset.primaryColor,
                                    fontSize = 12.sp,
                                    fontWeight = FontWeight.Bold
                                )
                            }
                            Slider(
                                value = humidity,
                                onValueChange = { viewModel.updateHumidity(it) },
                                valueRange = 0f..100f,
                                colors = SliderDefaults.colors(
                                    thumbColor = currentPreset.primaryColor,
                                    activeTrackColor = currentPreset.primaryColor.copy(alpha = 0.8f),
                                    inactiveTrackColor = Color.White.copy(alpha = 0.1f)
                                ),
                                modifier = Modifier
                                    .height(32.dp)
                                    .testTag("humidity_slider")
                            )
                        }
                    }
                }
            }

            Text(
                text = "3D Weather Simulator Engine v1.2.0 • Pure Compose Canvas Projections",
                color = Color.White.copy(alpha = 0.25f),
                fontSize = 8.sp,
                fontWeight = FontWeight.SemiBold,
                textAlign = TextAlign.Center,
                modifier = Modifier.padding(top = 16.dp, bottom = 8.dp)
            )
        }
    }
}

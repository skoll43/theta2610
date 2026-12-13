# D2-01 · Cartas compatibles para dibujos poligonales

La [etapa posterior por bandas](Bandas.md) obtiene los discos y las
cuerdas sin los certificados de enderezamiento de esta etapa.

**Resultado del 12 de diciembre de 2026.** Lean 4 construye las cartas de
todos los cortes a partir de una realización poligonal común y de datos de
enderezamiento. Calcula los signos a partir de los segmentos originales.
Para Θ(2,6,10) comprueba el orden de las aristas mediante dos condiciones
de orientación, una por polo.

La conclusión es condicional. La realización poligonal y la posibilidad
de enderezar cada camino con los movimientos admitidos siguen siendo datos
de entrada. En particular, este resultado no afirma que exista un dibujo
de Θ(2,6,10) ni demuestra su exclusión.

## Cómo usar los teoremas

Los nombres siguientes pertenecen al espacio `Db666.D2Geometry`.

| Datos disponibles | Teorema y resultado |
| --- | --- |
| Una realización poligonal con parametrizaciones fieles | [`PlanarDrawing.planarization`](Continuous/D2Planarization.lean) divide las aristas en segmentos cuyos interiores son disjuntos. |
| Segmentos ya subdivididos y una secuencia de movimientos comprobada por corte | [`theta_polygonal`](Continuous/D2PolygonTheta.lean) obtiene las lecturas simultáneas y la satisfacción de las 15.288 cláusulas de orden. |
| Un camino con proyección creciente por corte, posiblemente después de movimientos preliminares, y pliegues que evitan los cruces | [`theta_monotone`](Continuous/D2CommonRefinement.lean) construye el enderezamiento con las velocidades correctas, deduce la subdivisión común y obtiene las mismas lecturas. |
| Un grafo finito cualquiera, con secuencias que llevan ambos brazos al eje y evitan los cruces | [`axis_charts`](Continuous/D2CommonRefinement.lean) da las cartas, la compatibilidad de marcos y las tres estrellas del corte. También identifica las coordenadas de cada arista en cada carta. |
| Los datos de `theta_polygonal` y una traza de auxiliares con `valid` y `readings` | [`polygonal_prefix`](Continuous/D2PolygonTheta.lean) conserva la asignación primaria en la extensión que satisface el prefijo de orden, K y D2. |

En los dos primeros resultados un mismo factor de escala vertical M > 0 y
un mismo límite δ > 0 sirven para todos los cortes ordenados y todos los
radios 0 < r ≤ δ. Las posiciones de los puertos describen los literales de
signo y orden incluso bajo extensiones que conserven las variables 1 a 1.938.

## Qué se pide del dibujo inicial

- `ParameterizedEdges` y `ExactArcs` relacionan los caminos inyectivos con
  los predicados de arco del modelo topológico. En los resultados para Θ
  se mantiene la clase de rotación `rot1`.
- [`PlanarDrawing`](Continuous/D2Planar.lean) da un solo homeomorfismo de
  la superficie a la compactificación del plano por un punto. Las aristas
  evitan el infinito. Cada parametrización es afín en una familia finita de
  intervalos cerrados que cubren [0,1]. Se admiten intervalos solapados.
- [`CrossBlocks`](Continuous/D2PolygonCross.lean) identifica, para cada par
  que se cruza, un segmento de cada arista que contiene el encuentro en
  su interior. El determinante de ambos desplazamientos debe ser distinto
  de cero. Un cruce en un codo requiere regularizar antes el dibujo.
- [`PlanarDrawing.Poles`](Continuous/D2PolygonTheta.lean) comprueba
  las direcciones salientes en los polos 0 y 1. Los índices de arista
  empiezan en cero. Antes de aplicar el bit de reflexión de la permutación
  original, las listas antihorarias son [0,2,8] y [1,17,7]. La prueba
  `poles_iff` muestra que estas dos condiciones equivalen a verificar
  todas las estrellas. En cada uno de los otros 15 vértices, retirar la
  arista de referencia deja una lista de un elemento.

## Planarización y cruces

[`PlanarDrawing.mesh`](Continuous/D2Planarization.lean) reúne, en cada
arista, los tiempos 0 y 1, todos los extremos de los bloques afines y los
tiempos de cruce. Los intervalos entre tiempos consecutivos cubren la
arista. Cada intervalo da un segmento recto no degenerado.
Si dos segmentos distintos tienen un punto común, ese punto es un extremo
de ambos. La demostración usa la inyectividad de las aristas y la unicidad
de los encuentros. No necesita `CrossBlocks`, la prueba de orientación en
los polos ni los datos de enderezamiento.

Se conservan dos subdivisiones con fines diferentes. En la planarización
un cruce es un vértice nuevo. Para determinar el signo se utilizan los
segmentos originales que pasan de un lado al otro del cruce. Así se puede
calcular su determinante antes de dividirlos.

## Cómo se endereza un camino

Los movimientos elementales son las transformaciones afines de determinante
positivo y las cizallas a trozos

```text
(x,y) ↦ (x, y + m · max(0, x−a)).
```

Cada una tiene inversa continua y fija el infinito al extenderla a la esfera.
Una lista finita de movimientos forma una `Word`. El primer elemento se
aplica primero. Una arista almacenada en sentido inverso usa 1−t. En el
sentido del camino v₁ → u → v₂, el primer brazo debe llegar a (t−1,0)
y el segundo a (t,0).

### Comprobación por extremos

[`Word.Safe`](Continuous/D2Word.lean) comprueba que, en cada paso, los
extremos ya transformados quedan en el mismo semiplano cerrado respecto
de la recta de pliegue. La condición se aplica segmento a segmento.
[`Polyline.image_nodes`](Continuous/D2FiniteImage.lean) deduce entonces
la igualdad en todo el intervalo a partir de las igualdades en sus extremos.
[`Straightening.chart`](Continuous/D2Planar.lean) usa las direcciones
laterales de los segmentos restantes para construir las ramas radiales.

El ejemplo `unsafe_midpoint` muestra por qué hace falta controlar el paso
por la recta de pliegue. Al aplicar m = −2 y a = 0 al segmento de (−1,0)
a (1,0), el punto medio permanece en (0,0). Interpolar solo las imágenes
de los extremos daría (0,−1).

### Generación de los movimientos

Si la poligonal ya es una gráfica y la abscisa es el tiempo requerido,
[`HingeGraph.interpolate`](Continuous/D2HingeGraph.lean) calcula las
pendientes entre nodos consecutivos. Resta la primera recta y después
cada cambio de pendiente mediante una cizalla. La construcción
[`Projected.straightening`](Continuous/D2Projected.lean) también admite
puntos añadidos dentro de esos segmentos.

Para una velocidad horizontal variable, cada nodo lleva un punto (x,y)
y su abscisa de destino s. Basta que x y s sean estrictamente crecientes
según la lista. [`Retiming`](Continuous/D2Retiming.lean) usa dos gráficas
interpoladas y un cuarto de vuelta.

1. Interpola los pares (x,y−s) y resta esa función de la ordenada. Cada
   nodo pasa a (x,s).
2. Aplica (x,s) ↦ (s,−x).
3. Interpola los pares (s,−x) y resta la segunda función. El nodo llega a
   (s,0). El teorema `Retiming.segments` prueba la fórmula para todos los
   puntos de cada segmento consecutivo.

[`MonotonePath`](Continuous/D2Monotone.lean) comprueba que cada segmento
de los dos brazos corresponde a dos nodos consecutivos en uno u otro
sentido. Admite una lista inicial de movimientos que coloque la poligonal
en esa posición y actúe de forma afín en cada segmento de los brazos.
La lista puede quedar vacía.

### Una subdivisión para todas las cartas

En la vía de `theta_monotone`, cada recta de pliegue debe evitar los puntos
de cruce en las coordenadas que tienen al llegar a ese paso. Esta es la
prueba finita `AxisWord.AvoidsCrossings`. Los pliegues pueden pasar por
vértices y atravesar otros segmentos.

[`LinearOn.oneMove_bounded`](Continuous/D2OneMove.lean) genera a lo sumo
dos intervalos por bloque y movimiento. [`Polyline.refine_words`](Continuous/D2Subdivision.lean)
construye una subdivisión válida para una familia finita de secuencias.
Cada cruce regular sigue siendo interior a un intervalo de ambas aristas.
[`common_subdivision`](Continuous/D2CommonRefinement.lean) conserva los
tiempos, las secuencias y toda la tabla de signos. Los nuevos vectores
terminales son múltiplos positivos de los anteriores, de modo que también
se conservan las rotaciones.

## Cómo se obtiene la compatibilidad

En la vía de `theta_polygonal`, la seguridad de los segmentos ya implica
la regularidad en los cruces. Si una recta de pliegue atravesara el punto
interior común de dos segmentos seguros, ambos tendrían que estar contenidos
en esa recta. Esto contradice su determinante no nulo.
[`Word.regular_of_cross`](Continuous/D2WordCross.lean) aplica este argumento
en cada paso. [`Straightening.compatible`](Continuous/D2PolygonCross.lean)
deduce un mismo cambio lineal positivo para las dos ramas cerca del cruce.
La componente vertical de la arista residual es distinta de cero, lo que
da la alternancia entre bancos.

En un vértice sí puede haber un pliegue. El signo del determinante de un
par de rayos puede cambiar. [`CycleCW`](Continuous/D2Cyclic.lean) usa
tres rayos p, q, r y pide que al menos dos de los determinantes de
(p,q), (q,r) y (r,p) sean negativos. La prueba conserva el orden circular
de las tres direcciones incluso con un pliegue en el vértice.
[`Straightening.stars`](Continuous/D2PolygonStars.lean) obtiene así el
orden de los puertos en v₁, u y v₂ a partir del dibujo original.

## Comprobación y alcance

La [guía de instalación](D2-01.md#reproducción) fija Lean y Mathlib 4.36.0.
Desde la raíz del proyecto se ejecuta

```sh
lake --no-ansi --wfail build
bash Continuous/check.sh ../mathlib4 --replay
```

En esta etapa se comprobaron 75 módulos continuos con `leanchecker`. Las 161 consultas de
[`D2Audit`](Continuous/D2Audit.lean) solo registraron `propext`,
`Classical.choice` y `Quot.sound`. El [registro](Auditoria-poligonal.txt)
detalla las comprobaciones. El script incluye
[ocho pruebas poligonales](tests/CheckD2Polygon.lean).
Entre ellas hay una trayectoria que retrocede en x, dos desplazamientos
horizontales de longitudes 2 y 5 que llegan a intervalos unitarios y una
subdivisión para dos pliegues que preserva un entorno de t = 1/8.
Las pruebas usan igualdades exactas sobre los reales de Lean. Las
construcciones que emplean elección o aritmética real son matemáticas
y no proporcionan un buscador ejecutable de certificados.

**Alcance del método por cartas.** Para generalizar este método habría que
llevar un camino poligonal simple arbitrario a una proyección creciente
mediante movimientos que eviten los cruces. La construcción directa por
bandas evita ese paso. Ambas vías presuponen una realización poligonal
común que aún hay que justificar desde el modelo topológico orientado.

Siguen abiertos el enlace geométrico con `Slit2DiskData`, las lecturas
auxiliares de la traza y la fórmula completa de `hRot1Encodes`. La
[comparación de las 324.141 cláusulas](README.md#comparación-con-la-instancia-archivada)
verifica el codificador del prefijo y no proporciona esas lecturas.

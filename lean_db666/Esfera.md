# Θ(2,6,10) · Del modelo abstracto al prefijo SAT

**Actualización.** [K13](K13.md) prolonga el resultado de esta etapa
hasta las 445.549 primeras cláusulas. Deduce las ecuaciones de ambos polos
con la misma hipótesis de dibujo en la esfera concreta.

## Resultado

En el modelo de la esfera usado en el proyecto, un dibujo de Θ(2,6,10)
induce una asignación que satisface las 324.141 cláusulas de orden, K y D2.
El [teorema de satisfacibilidad](Continuous/SphereBridge.lean) se enuncia así.

```lean
theorem theta_sat_prefix (U : TopologicalS2Thrackle model theta2610SimpleGraph) :
    ∃ g : Assign, archivedPrefix.eval g = true
```

El teorema más preciso, `Concrete.theta_prefix`, conserva los valores
primarios de las curvas continuas. Lean construye la carta plana y elige
su orientación. El orden de los cruces se lee en las parametrizaciones
originales. Los signos se leen en esa carta mediante los giros de tres ramas.
La asignación final coincide con esos datos en los identificadores 1 a 1.938.

La afirmación es una implicación. No afirma que exista el dibujo ni que el
prefijo sea insatisfacible. La entrada `TopologicalS2Thrackle` conserva todos
sus campos, incluidos los dardos y los datos de Euler de la planarización.
La prueba del prefijo ya no pide como hipótesis adicionales una carta,
`TurnPoles`, `rot1`, una orientación específica o `EdgeChainRealization`.

## Qué significa realizar el modelo

El tipo [`S2JordanSchoenfliesModel`](Db666Verify/ContinuousTopologyBridge.lean)
contiene predicados de pertenencia, interior, cruce y separación. Sus campos
no fijan una topología sobre `Point`. El
[modelo concreto](Continuous/D2ConcreteSphere.lean) usa la compactificación
por un punto del plano real. Sus arcos son funciones continuas e inyectivas
del intervalo unidad. En cada cruce una carta común lleva las dos ramas
a los ejes de coordenadas dentro de un cuadrado abierto.

El proyecto ofrece tres maneras de utilizar la prueba.

| Datos disponibles | Teorema |
| --- | --- |
| Un dibujo en `Concrete.model` | [`Concrete.theta_prefix`](Continuous/SphereBridge.lean) |
| Un modelo abstracto provisto de una realización de puntos, arcos y cruces | [`SphereRealization.theta_prefix`](Continuous/SphereRealization.lean) |
| Arcos parametrizados exactos de un dibujo particular y una carta plana con las cuatro ramas alternadas en cada cruce | [`prefix_of_alternating`](Continuous/SphereBridge.lean) |

En la segunda vía, `SphereRealization` recibe una biyección de puntos con la
esfera y un arco concreto para cada arco abstracto. Exige que se respeten
los extremos, la pertenencia y el interior, y que los cruces transversales
admitan las cartas de ejes. El modelo recibe la topología inducida por la
biyección. Lean deduce las parametrizaciones, la exactitud de los arcos y
las cartas necesarias para cada dibujo. `Concrete.realization` realiza la
propia esfera mediante la identidad.

Si el modelo ya tiene una topología y solo se conocen estos datos para las
aristas del dibujo, [`SphereTransport.drawing`](Continuous/SphereTransport.lean)
lo transporta mediante un homeomorfismo. Preserva vértices, cruces, tiempos,
permutación de dardos y bits de rotación. [La vuelta a la carta original](Continuous/SpherePullback.lean)
demuestra que las cuatro ramas se alternan. Este transporte se limita a la
geometría utilizada por el dibujo. No requiere transportar todas las curvas
de Jordan abstractas ni demostrar el teorema de Schoenflies para toda curva.

### Por qué la realización es una condición real

El pentagrama C₅ incluido en el núcleo es un ejemplo de
`TopologicalS2Thrackle` con cadenas de dardos. Su modelo tiene 22 puntos.
Ninguna topología en ese conjunto proporciona un homeomorfismo con la esfera
o una parametrización inyectiva del intervalo unidad. Lean verifica
[`insufficient_abstract_data`](Continuous/SphereRealization.lean).

El ejemplo descarta una identificación geométrica de **todos** los modelos
abstractos con la esfera. No descarta redibujar un grafo en otro modelo,
ni proporciona un contraejemplo para Θ(2,6,10).

## Por qué el segundo polo queda determinado

Las tres rutas del grafo unen los polos 0 y 1 y tienen longitudes 2, 6 y
10. La ruta corta consta de las aristas 0 y 1. Elegimos una orientación de
la carta en la que el orden del primer polo es `[0,2,8]`. Si hace falta,
[la reflexión](Continuous/SphereMirror.lean) cambia el signo de los giros y
[conserva la alternancia](Continuous/SphereAlternating.lean) en los cruces.

Cortamos sobre la arista 0. En un extremo del corte hay dos salidas, de
las aristas 2 y 8. En el otro solo está la de la arista 1. Por eso
[`first_slots`](Continuous/SphereCut.lean) puede leer el orden de la
frontera usando únicamente el primer polo. La versión de [K2 módulo 2](Continuous/SphereParity.lean)
también requiere solo ese polo. Esto evita suponer de antemano el orden
que se intenta demostrar.

Agregamos la pierna de la arista 1 en el polo 1 a cada una de las dos rutas
largas. Se obtienen listas de 12 y 20 piernas que tienen en común esa única
etiqueta. Para cada uno de los 240 pares, formamos la paridad de dos bits.

- El puerto de la primera pierna precede al de la segunda en la numeración
  lineal de la frontera.
- Las dos piernas contienen su cruce obligatorio.

Sumamos estos bits módulo 2 de dos formas. [`SphereGrid`](Continuous/SphereGrid.lean)
prueba que las dos enumeraciones son permutaciones de las mismas listas.

**Por aristas.** Entre los dos caminos largos hay 6 × 10 − 2 = 58 cruces
obligatorios. Los dos pares excluidos comparten un polo. Al añadir la
arista 1 se suman 5 y 9, lo que da 72. [`hits`](Continuous/SphereHits.lean)
prueba que las piernas contabilizan cada cruce una vez. En cuanto a las
comparaciones, los dos bancos de la banda tienen órdenes inversos.
[`bank_comparisons`](Continuous/SphereBanks.lean) da 15 bloques impares.
La paridad conjunta es impar.

**Por vértices.** Cada uno de los 6 × 10 bloques compara dos pares de
piernas. En 59 bloques los vértices son distintos. [`rect_zero`](Continuous/SphereRect.lean)
aplica K2 para demostrar que su paridad es cero. Solo queda el bloque del
polo 1 consigo mismo. Ahí las tres aristas son incidentes y ningún cruce
contribuye. La paridad impar que queda fuerza el orden `[1,17,7]` en
la frontera. El trípode exterior da el [giro del segundo polo](Continuous/SphereForced.lean).

El argumento comienza en un representante poligonal que conserva los
giros. [`turns_of_poles`](Continuous/SphereTurnTransfer.lean) devuelve el
resultado a las curvas continuas. [`matching_turns`](Continuous/SphereBridge.lean)
vale en ambas orientaciones.

## La orientación archivada y los dardos

La prueba anterior determina el orden geométrico. La estructura abstracta
guarda también una permutación de dardos. Para reutilizar la numeración
de las tablas del codificador, cuando el primer bit almacenado es verdadero
se [invierte la permutación](Continuous/SphereReverse.lean). Los arcos y
los tiempos de cruce permanecen iguales. La prueba de [invariancia de Euler](Continuous/SphereEuler.lean)
verifica también la operación sobre los arreglos del núcleo. Se complementan
los dos bits y [se conserva la clase combinatoria](Continuous/SphereNormalize.lean).

Esta operación no demuestra `rot1` para cualquier permutación almacenada.
La vía geométrica de [`SphereOriented`](Continuous/SphereOriented.lean)
usa directamente los giros reales para construir las bandas. Si además
se dispone de una cadena por arista, el
[teorema previo del núcleo](Db666Verify/EdgeChainRealization.lean)
excluye `rot0` para esa permutación.

## Comprobación de la base SAT

El [lector de LRAT](Db666Verify/LratVerifyFast.lean) leyó el DIMACS de
referencia en un `FastClauseDB`. La [prueba ejecutable](tests/CheckSphereLayout.lean)
confirmó la posición inicial vacía y el orden exacto de las cláusulas.

| Parte de la fórmula base | Cláusulas | Variables auxiliares |
| --- | ---: | --- |
| Orden, K y D2 | 324.141 | 1.939 a 63.592 |
| K13, R-III y simetría | 160.640 | 63.593 a 103.139 |
| **Total** | **484.781** | |

Las dos partes comparten solo los identificadores primarios 1 a 1.938.
[`check_sound`](Continuous/SphereLayout.lean) demuestra que un resultado
positivo del comprobador implica cobertura de las cláusulas y separación
de los auxiliares. [`splice`](Continuous/SphereRepresentative.lean)
permite entonces combinar dos asignaciones que coinciden en las primarias.
La ejecución del comprobador sobre los bytes del archivo es una prueba
externa al kernel. El teorema de corrección del comprobador sí está
demostrado en Lean.

**Lo que falta.** Para usar [`checked_reduction`](Continuous/SphereLayout.lean)
hay que justificar la elección de un representante para R-III y simetría,
extender sus primarias a la parte restante y aportar las refutaciones por
hoja para esa misma base. La ejecución descrita cubre la CNF base. Los
119.449 cortes T externos necesitan justificación e integración aparte.
[`SphereReduction.Covers`](Continuous/SphereReduction.lean) admite también
una base ampliada si se acredita la cobertura de todas sus cláusulas.

## Reproducción

La [guía del proyecto](README.md#reproducción) indica cómo preparar el
núcleo y Mathlib 4.36.0. Tras esa preparación, estos comandos reproducen
la prueba geométrica y el cotejo directo de la base.

```sh
python3 -B tests/check_k_d2_trace.py tests/theta2610 --trace .lake/operations.txt --cnf .lake/original.cnf
K_PREFIX=.lake/original.cnf bash Continuous/check.sh ../mathlib4 --replay
```

Las [ocho pruebas nuevas](tests/CheckSphere.lean) incluyen los dos órdenes
posibles en el polo, el cambio de paridad al omitir una comparación y la
inversión de dardos en el pentagrama. La [auditoría](Auditoria-esfera.txt)
registra los 337 módulos y las 1.354 consultas de axiomas de la capa continua.

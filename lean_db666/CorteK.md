# K · El corte de una arista y las estrellas de Θ(2,6,10)

**Actualización.** La [prueba de K2](InterseccionK.md) completa las
233.588 cláusulas que faltaban en esta selección de K1.

**Resultado principal.** En el modelo concreto de la esfera, bajo las
hipótesis indicadas abajo, Lean construye una sola asignación que satisface
las cláusulas de orden, las de K1 con sus comparadores y el bloque de D2
cuerda–cuerda. [El teorema](Continuous/KTheta.lean) es
`Db666.D2Geometry.Concrete.theta_archived_k1_d2`. Su fórmula es

```lean
orderCNF ++ starRows false ++ archivedPairs
```

| Parte seleccionada del archivo | Cláusulas |
| --- | ---: |
| Orden de los cruces | 15.288 |
| Definiciones de las 78 comparaciones que crean variables para K1 | 468 |
| Paridades de las 30 ternas de K1 | 111 |
| D2 cuerda–cuerda en los 21 cortes | 74.686 |
| **Total** | **90.553** |

El [cotejo conjunto](tests/CheckKProjection.lean) reconstruyó esta misma
expresión y comprobó cada fila contra el DIMACS archivado. Conservó el
orden relativo y los identificadores. Las filas de K1 se distribuyen en
18 bloques intercalados con K2. Al extraerlas quedan huecos en la numeración.
El ID máximo es 63.592 y se utilizan 15.838 variables distintas.

## Qué se supone y qué se obtiene

Se parte de un thrackle topológico en `Concrete.model`, una familia plana
de sus arcos parametrizados, la clase `rot1` y la concordancia entre los
giros geométricos de los dos polos y las rotaciones de la familia
(`TurnPoles`). La especialización al archivo requiere que el bit de
reflexión extraído sea falso. El teorema general `theta_k1_d2` respeta
cualquiera de las dos orientaciones y admite cualquier lista de cortes
D2. Ambos conservan las 1.938 variables primarias del dibujo continuo.

En particular, la satisfacción de las cláusulas K1 se deduce de la
geometría. La prueba construye sus variables auxiliares. La identificación
de las filas generadas con las del archivo es una verificación ejecutable
sobre los datos de referencia. La existencia de un dibujo sigue siendo una
hipótesis de la implicación.

## Cómo se obtiene la correspondencia

1. **Un único radio.** [`theta_k_bands`](Continuous/KTheta.lean) usa la
   misma aproximación poligonal para K y D2. Para toda tolerancia positiva
   existe una anchura máxima positiva. Cualquier radio positivo hasta esa
   cota sirve simultáneamente para todos los cortes de ambas familias.
2. **Una o dos salidas.** El [contacto](Continuous/KContact.lean) de otra
   arista con la de corte es único. El [subnivel](Continuous/KSublevel.lean)
   de la distancia al corte es un intervalo cerrado alrededor del contacto.
   Si comparten un vértice, sólo una dirección deja el intervalo. Si son
   independientes, hay una salida a cada lado. La [separación](Continuous/KSeparate.lean)
   deja fuera los vértices ajenos y los cruces residuales.
3. **Una salida por etiqueta.** [`exterior`, `boundary` y `port`](Continuous/KAdapted.lean)
   cubren todos los puntos exteriores, incluidos los de la frontera.
   [`realize_label`](Continuous/KReading.lean) da un único puerto por
   arista y vértice exterior incidente. La parte adyacente al corte
   también se trunca geométricamente.
4. **El orden real de la frontera.** Para comparar tres salidas, se toma
   el contacto intermedio sobre la arista de corte. Desde allí se construye
   un [trípode interior](Continuous/KWalk.lean). Si dos contactos coinciden,
   se distinguen las ramas opuestas de un cruce de las dos ramas de una
   esquina. El [orden cíclico](Continuous/KMedian.lean) coincide con el de
   las 72 posiciones posibles del código. Las posiciones sin salida
   quedan vacías.
5. **Las estrellas.** Las tres piernas de un polo exterior forman un
   [trípode](Continuous/KTripod.lean) en el disco complementario.
   [`leg_rotation`](Continuous/KRotation.lean) pasa del giro antihorario
   en el polo al orden positivo de las salidas. [`k1_sat`](Continuous/KReading.lean)
   traduce ese giro a la paridad que pide el programa. Los vértices
   de grado dos no generan ternas.
6. **La misma asignación.** [`fill`](Continuous/KCache.lean) asigna un
   valor a cada comparación necesaria. [`star_fresh`](Continuous/KIds.lean)
   demuestra la separación de las claves con los 18 valores iniciales
   tomados del codificador y las dos orientaciones. La [lista K1](Continuous/KStarBatch.lean)
   utiliza sólo variables inferiores a 49.771. El teorema de [D2](Pares.md)
   extiende la asignación desde ese ID sin cambiar los valores anteriores.

| Tramo de la frontera positiva del disco complementario | Orden |
| --- | --- |
| Banco izquierdo | Creciente según el parámetro de cruce |
| Esquina de llegada | Horario desde la arista de corte |
| Banco derecho | Decreciente según el parámetro de cruce |
| Esquina de salida | Horario desde la arista de corte |

Así, si el signo de una arista respecto al corte es positivo, su pierna
desde la cola termina en el banco izquierdo. Su otra pierna termina en
el derecho. Al invertir el signo cambian de banco.

## Preparación de K2

Dos piernas de un vértice forman una [cuerda simple propia](Continuous/KChord.lean).
Para dos cuerdas de vértices distintos hay cuatro pares posibles de piernas.
Las [consultas de pertenencia](Continuous/KMeets.lean) identifican los cruces
interiores de aristas independientes. Las [piernas dependientes](Continuous/KDisjoint.lean)
son disjuntas, incluso si proceden de una misma arista original.

[`KChord.event_equiv`](Continuous/KEvents.lean) da una biyección entre los
pares activos y los puntos comunes de las dos cuerdas. En particular,
hay a lo sumo cuatro cruces y ninguno se cuenta dos veces.
[`KChart.in_arc`](Continuous/KArc.lean) lee el arco positivo real cuando
se satisfacen las definiciones de comparación y de paridad.
[`KChord.zero_identity`](Continuous/KZero.lean) demuestra que los dos
indicadores de arco coinciden si no hay cruces.

La [prueba posterior](Continuous/KIdentity.lean) ordena los cruces a lo largo
de la segunda cuerda y deduce el signo de cada cambio de lado. Así aplica
[`KIntersection.integer_intersection`](Db666Verify/KIntersection.lean)
y permite componer las extensiones de las cláusulas restantes de K2.
El [README](README.md#obligaciones-pendientes)
enumera las condiciones posteriores de la prueba global.

## Verificación y reproducción

La [auditoría](Auditoria-corteK.txt) registra las fuentes comprobadas y
las dependencias lógicas. En las dos orientaciones, por separado, el
[lector Lean](tests/CheckKPorts.lean) cotejó 16.758 llamadas a `prec`,
8.034 aciertos de caché, 30 ternas K1 y 5.556 llamadas a `in_arc`.
Las 82.885 cláusulas de esta prueba incluyen las 579 de K1. El lector
omite las 151.282 cláusulas de términos y ecuaciones de K2. Se rechazaron
15 alteraciones de la traza y cuatro asignaciones incorrectas de IDs.
Reflejar las rotaciones cambió 48 de los 78 IDs asignados a claves K1
y 399 de las 579 filas en sus posiciones respectivas. Sólo la primera
orientación se compara con el DIMACS archivado.

Desde la raíz del proyecto, con [Mathlib 4.36.0 preparado](D2-01.md#reproducción),
ejecuta

```sh
lake --no-ansi --wfail build
python3 -B tests/check_k_d2_trace.py tests/theta2610 --trace .lake/operations.txt --cnf .lake/original.cnf
python3 -B tests/check_k_ports.py tests/theta2610 .lake/k-ports.txt
K_PORTS=.lake/k-ports.txt K_DIMACS=.lake/original.cnf bash Continuous/check.sh ../mathlib4 --replay
sha256sum .lake/d2/projection.cnf
```

El [README](README.md#reproducción) incluye las pruebas de regresión
de los bloques anteriores. Las siguientes huellas SHA-256 corresponden
a los datos usados.

| Archivo | SHA-256 |
| --- | --- |
| `K_proof_checkpoint_v3_8.md`, secciones 2 a 5 y codificador | `03428e7a11f431a895b4460d23afa0320324553b67555bf42d725b30eecdb028` |
| `tk_db666_proto.py` | `e4f5952880de2806551e25c93e7288151c840a60245d0e8aed694827766d5e07` |
| `k-ports.txt` | `5e89c70f2b6877feb518097afac2ea54ec3b4be837fcc230993bb07549e14d92` |
| `projection.cnf` descomprimido | `dc313f04e2006a748e3d5f9083bb0d1bdf2672066aa2da08947e3902e5e88e1d` |

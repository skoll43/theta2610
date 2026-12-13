# Thrackle Θ(2,6,10) · Quedan 63 bloques en Lean 4

**[Prueba del bloque 26](Bloque-26.md)** · [Explorador](Bloques-63.html) · [Firmas](tests/audit-26/enunciados.txt) · [Auditoría](Auditoria-26.txt)

**124 de 293 hojas descartadas.** Las 169 pendientes se cubren exactamente
con 63 bloques, el mínimo para esa región. La inexistencia global sigue abierta.

[`Concrete.theta_after_block26`](External/C26Theorem.lean) demuestra que cualquier
dibujo en la esfera concreta daría un mismo modelo en las dos listas.
Una sola refutación de cinco signos descarta el bloque 26 y las hojas
97 y 117, con 7.094 inferencias verificadas en el kernel.

Se mantienen los [números de bloque originales](tests/audit-26/bloques.csv).
El [mapa de hojas](tests/audit-26/asignacion.csv) muestra el destino de
cada rama. La [herramienta de reutilización](tests/Reuse.md) extrae las
unidades de una prueba y busca todos los destinos compatibles.

El bloque 21 cuenta con un [piloto ejecutable](tests/audit-26/piloto21.txt)
para diez hojas. Sigue pendiente su demostración en el kernel.

## Etapas anteriores

La [reducción a 64 bloques](Bloques-64.md) estableció la cobertura exacta y
mínima de las 171 hojas que quedaban tras [excluir la 23](Hoja-23.md).
Las 122 exclusiones anteriores comprendían 26 por K, 55 por D2 y 41 por
refutaciones locales. De estas últimas, 39 se justificaron en la
[reducción inicial](Reduccion.md) y después se añadieron la
[hoja 277](Hoja-277.md) y la [hoja 23](Hoja-23.md).

**[Coloración de Jordan y cortes T](Triangulos.md)** · [Auditoría de los triángulos](Auditoria-triangulos.txt)

[`Concrete.theta_sat_T`](External/TTheorem.lean) demuestra que cualquier
thrackle en la esfera concreta daría una misma asignación que satisface
la base rot1 y todos los lotes de cortes T aceptados por el verificador.
Lean reconstruyó 282 grafos, verificó 119.449 cortes y cotejó las 604.230
cláusulas de la fórmula combinada.

**[Simetría y base completa](Simetria.md)** · [Comparación interactiva](Simetria.html) · [Auditoría de simetría](Auditoria-simetria.txt)

[`Concrete.theta_sat_rot1`](External/SymTheorem.lean) da la asignación para las
**484.781 cláusulas** de la base. La fórmula generada por Lean coincide
byte por byte con el DIMACS archivado.

**[R-III · Teorema para la esfera concreta](R3-Teorema.md)**

[`Concrete.theta_sat_r3`](External/R3Theorem.lean) demuestra que todo dibujo
esférico de Θ(2,6,10) en el modelo concreto da lugar a un modelo de las
**484.753 primeras cláusulas**. El representante normal se alcanza en
hasta 508 movimientos y conserva los 132 signos de la carta orientada.
Las 1.938 variables primarias corresponden al dibujo final.

[La cara vacía y sus lados](R3-Schonflies.md) · [Compresión interactiva](R3-compresion.html) · [Normalización](R3.md) · [Auditoría de R-III](Auditoria-r3-final.txt)

**[K13 · Los dos cortes de tres brazos](K13.md).**
[`Concrete.theta_sat_k13`](Continuous/K13Sphere.lean) prueba que todo dibujo
en la esfera concreta induce una asignación que satisface las **445.549**
primeras cláusulas. K13 aporta 121.408 de ellas y conserva los 1.938 bits
primarios compartidos por el resto de la prueba. El [cotejo ejecutable](tests/CheckK13.lean)
reproduce ese prefijo del DIMACS en el orden original.
[Auditoría de K13](Auditoria-k13.txt).

El núcleo usa Lean 4.36.0 y Lake sin dependencias externas. Integra la base v3.8,
los cuatro módulos de Factor 5 de v3.9 y la formalización finita de K y D2.
La instancia de referencia es `rot1`, con D2 en modo cuerda–cuerda.

**[Del modelo abstracto a la esfera y al prefijo](Esfera.md).**
[`Concrete.theta_prefix`](Continuous/SphereBridge.lean) toma como única
entrada un `TopologicalS2Thrackle` de Θ(2,6,10) en la esfera concreta.
Construye la carta, deduce el segundo giro del primero por [paridad](Continuous/SphereForced.lean)
y obtiene una asignación para las 324.141 cláusulas. La versión
[`SphereRealization.theta_prefix`](Continuous/SphereRealization.lean)
se aplica al modelo abstracto cuando se da una realización de sus puntos,
arcos y cruces. El [ejemplo finito](Continuous/D2FiniteCounterexample.lean)
explica por qué hace falta distinguir las dos entradas.
[Auditoría de Lean](Auditoria-esfera.txt).

**[K2 · Intersección orientada y prefijo completo](InterseccionK.md).**
[`Concrete.theta_archived_prefix`](Continuous/KEncoding.lean) obtiene una
sola asignación para las 324.141 cláusulas de orden, K y D2 a partir de un
dibujo en la esfera concreta con las hipótesis de carta, rotación y
orientación indicadas allí. La prueba deduce el recorrido por los cruces
y sus signos a partir del dibujo. El [cotejo directo](tests/CheckKPrefix.lean)
compara la misma fórmula con el DIMACS sin usar la traza de operaciones.
[Auditoría de Lean](Auditoria-interseccionK.txt).

**[K1 · Corte de una arista y orden de las estrellas](CorteK.md).**
[`Concrete.theta_archived_k1_d2`](Continuous/KTheta.lean) da una sola
asignación para orden, K1 y D2 bajo las hipótesis geométricas de la
esfera y la orientación archivada. La selección suma 90.553 cláusulas.
Las 579 de K1 conservan los identificadores originales, con los huecos
de K2. Los [eventos de K2](Continuous/KEvents.lean) ya corresponden uno
a uno a los puntos comunes de las dos cuerdas.
[Auditoría de Lean](Auditoria-corteK.txt).

**[D2-06 · Intersección con signo de dos cuerdas](Pares.md).**
[`Concrete.theta_pairs`](Continuous/D2PairTheta.lean) demuestra que la
asignación geométrica se puede extender a todo el bloque cuerda-cuerda
de D2 conservando cualquier prefijo compatible ya satisfecho. La prueba
obtiene los cambios de lado de las curvas en el disco exterior.
El [cotejo ejecutable](tests/CheckD2Pairs.lean) reprodujo las 74.686
cláusulas de D2 en el orden archivado, con sus 13.822 identificadores
nuevos. [Auditoría de Lean](Auditoria-pares.txt).

**[D2-05 · Segundo puerto en el arco abierto](Arco2.md).**
[`Concrete.theta_arc2`](Continuous/D2SecondTheta.lean) interpreta
`in_arc_e2_pt` en los tramos 2, 3 y 4. Para un par de cuerdas,
[`both_ports`](Continuous/D2SecondCompilation.lean) da los dos indicadores
del mismo arco con una asignación común. En los 21 cortes archivados se
cotejaron 41.252 cláusulas de D2-02 a D2-05. La [auditoría](Auditoria-arco2.txt)
incluye las dependencias de las pruebas y las huellas de los archivos.

**[D2-04 · Primer puerto en el arco abierto](Arco1.md).**
[`Concrete.theta_arc1`](Continuous/D2FirstTheta.lean) conecta
`in_arc_e1_pt` con el orden real de los puertos en los tramos 6, 7 y 0.
Incluye las guardas de la variante cuerda-pata. Los 21 cortes archivados
cubren los 2.430 pares de cuerdas sin repeticiones. Las definiciones de
D2-02 a D2-04 cotejadas con el codificador suman 28.778 cláusulas.

**[D2-03 · Cruces en la cuerda abierta](Cruces.md).** La consulta
`meets_chord(g,f)` es verdadera si y solo si el cruce de f con g está
en el interior de la cuerda de f. [`Concrete.theta_meets`](Continuous/D2MeetTheta.lean)
incorpora la caché dirigida y los campos de D2-02 en una asignación
común a todos los cortes comprobados. En los 21 cortes archivados se
cotejaron las 4.152 llamadas y las 16.304 cláusulas de ambas etapas.

**[D2-02 · Cuerdas intermedias](Cuerdas.md).** Para cada arista residual
que no incide en el centro del corte, Lean identifica el único par de
puertos que delimita la cuerda y demuestra la lectura de sus campos.
[`Concrete.theta_chords`](Continuous/D2ChordTheta.lean) obtiene una
asignación común para todas las filas de una lista y conserva las cláusulas
de orden. Los 21 cortes archivados dieron 330 cuerdas y 2.256 cláusulas XOR.

**[Regularización en la esfera](Regularizacion.md).** Para un thrackle con
arcos continuos e inyectivos en la esfera concreta,
[`Concrete.regularize`](Continuous/D2ConcreteTheta.lean) obtiene un
representante poligonal con cruces transversales. Conserva los parámetros
de todos los encuentros y el orden cíclico en cada punto marcado. La
aproximación puede ser tan cercana como se desee en la carta plana.
Para Θ en `rot1`, [`Concrete.theta`](Continuous/D2ConcreteTheta.lean)
usa las dos comparaciones de orientación en los polos para conectar las
1.938 variables primarias del dibujo continuo con las bandas del representante.

**D2-01** incorpora seis módulos al núcleo. La extensión separada de
`Continuous/` incluye ya 395 módulos con Mathlib 4.36.0. La [construcción por bandas](Bandas.md)
obtiene el disco adaptado, el disco complementario y las cuerdas intermedias
para cada camino de corte de una realización poligonal común. Una misma cota
de anchura sirve para todos los cortes. El teorema
[`PlanarDrawing.adapted_windows`](Continuous/D2AdaptedWindows.lean) permite
fijar de antemano los entornos de los encuentros.

**[Puertos y orden cíclico](Puertos.md).** Para Θ(2,6,10) en `rot1`,
[`theta_marked_bands`](Continuous/D2MarkedTheta.lean) identifica los puertos
de la frontera con los ocho tramos del codificador. La numeración finita
reproduce el orden geométrico mediante `cwStrictBetween`. Se parte de una
realización poligonal parametrizada con `ExactArcs`, cruces transversales
en bloques afines y las dos comparaciones de orientación en los polos.

La vía anterior por cartas se documenta en [D2-01](D2-01.md),
[orientación](Orientation.md) y [cartas poligonales](Polygonal.md).
[`PlanarDrawing.planarization`](Continuous/D2Planarization.lean) divide
las aristas poligonales en los cruces y demuestra que los tramos distintos
solo se tocan en extremos comunes.
[`theta_polygonal`](Continuous/D2PolygonTheta.lean) obtiene una asignación
primaria común a todos los cortes a partir de un dibujo poligonal con cruces
transversales, dos pruebas de orientación en los polos y certificados de
enderezamiento. [`theta_monotone`](Continuous/D2CommonRefinement.lean)
genera los movimientos y la subdivisión común en el caso de proyecciones
crecientes con pliegues que evitan los cruces.

## Qué se demostró

[`PlaneFamily.normalized_prefix`](Continuous/SphereBridge.lean) parte de
arcos parametrizados exactos y cruces alternantes en una carta plana.
Elige esa carta o su reflejo. Los signos y órdenes de las 1.938 variables
primarias proceden de las curvas continuas en la carta elegida. Se elimina
la necesidad de suministrar la orientación archivada, `TurnPoles` y la
clase combinatoria de rotación para obtener el prefijo. La conclusión
sobre la permutación original de los dardos sigue requiriendo su propia
justificación.

La prueba geométrica en [`KEncoding`](Continuous/KEncoding.lean) usa los
generadores de cláusulas de Lean. [`KChord.signed_identity`](Continuous/KIdentity.lean)
demuestra la igualdad entera para cero a cuatro cruces entre dos cuerdas.
`Concrete.theta_order_k_d2` admite las dos orientaciones y una lista de
cortes de D2. La especialización al archivo usa el bit de reflexión falso
y los 21 cortes de dos aristas. Ambas conservan las 1.938 variables primarias.

Por otra vía, en `Db666Verify/Theta2610KD.lean`, el teorema
`Db666.Theta2610Encoder.topological_order_K_D2` construye una asignación
para el prefijo de orden, K y D2 a partir del patrón de cruces y de una traza
válida con lecturas geométricas. La asignación conserva las 1.938 variables
primarias. Las hipótesis precisas están en `Reading` y `readings`.

| Módulos | Resultado |
| --- | --- |
| `KPortOrder`, `KStar` | Precedencias, pertenencia a arcos, plegado de constantes y paridad de las estrellas bajo datos de separación de Jordan. |
| `KIntersection` | La suma de contribuciones de los cuatro pares de patas se obtiene de los cambios locales de lado a lo largo del recorrido. |
| `KSignedSum`, `KGroupedSum` | Equivalencia entre la igualdad entera y la existencia de una extensión SAT. La construcción de indicadores conserva las cláusulas previas y admite literales correlacionados. |
| `D2Chord`, `D2Intervals`, `D2Pair` | Seis modos de cuerda, cruces interiores, puertos, paridad y orientación. La variante opcional cuerda–pata se trata localmente con sus guardas. |
| `D2Incidence`, `D2Bands`, `D2Corners`, `D2Boundary`, `D2Orientation` | Encuentros, pegado de ocho tramos, división de esquinas y transporte de los signos y órdenes a la orientación del camino. |
| `D2ThetaRotation` | En la clase `rot1`, las listas del codificador reproducen los 36 dardos originales con un único bit de reflexión global. |
| `KDTrace` | Composición de las operaciones en orden de emisión, con comprobación de identificadores frescos y conservación del prefijo. |

`to_fast_model` conecta el prefijo con `FastClauseDB` cuando la asignación se
extiende a las cláusulas restantes. `no_chain_of_KD_and_rest` combina esta
implicación con la exclusión de `rot0` y la cobertura de los 293 cubos de
`rot1`. Ambos resultados son condicionales.

## Comparación con la instancia archivada

El script de Python regenera la CNF de 103.139 variables y 484.781 cláusulas,
comprueba su igualdad byte a byte con el original y extrae una traza de
operaciones. El programa Lean vuelve a construir las cláusulas de orden desde
el grafo y las de K y D2 desde los operandos de la traza. Comprueba las
posiciones, la numeración de las variables, los signos y el orden de los literales.

| Familia | Cláusulas | Intervalo de índices desde cero |
| --- | ---: | --- |
| Orden | 15.288 | 0–15.287 |
| K | 234.167 | 15.288–249.454 |
| D2 | 74.686 | 249.455–324.140 |
| K13, polo 0 | 60.704 | 324.141–384.844 |
| K13, polo 1 | 60.704 | 384.845–445.548 |
| **Hasta K13** | **445.549** | **0–445.548** |
| R-III | 39.204 | 445.549–484.752 |
| **Hasta R-III** | **484.753** | **0–484.752** |
| Simetría | 28 | 484.753–484.780 |
| **Base rot1** | **484.781** | **0–484.780** |
| Cortes T | 119.449 | 484.781–604.229 |
| **Combinada** | **604.230** | **0–604.229** |

La ejecución coincidió en las 44.184 operaciones de K y D2, con 61.654
identificadores nuevos. Las 5.208 llamadas de suma generaron 140.332 cláusulas.
Las otras 168.521 cláusulas de K y D2 también se comprobaron con tablas de
verdad locales en Python. La lectura de los archivos y esta comparación son
comprobaciones ejecutables. La prueba geométrica del prefijo genera su propia
fórmula. Solo el teorema anterior de `Theta2610KD` toma la traza como parámetro.

## Obligaciones pendientes

1. Refutar los 63 bloques de `ThetaT.LBatch.C26.blocks`.
   [`C26.of_batches`](External/C26Theorem.lean) permite elegir cortes T
   por bloque y decidir si incluir la cláusula aprendida.
   `C26.of_files` conserva los índices del 1 al 64 salvo el 26.
   `C26.of_cover` permite también refutar cubos más amplios.
2. Para verificar también la numeración histórica exacta, queda el bloque
   K₁,₃ descrito en [el informe](Reduccion.md). Esta comprobación es
   independiente de la reducción geométrica.
3. La vía esférica cubre `Concrete.model` y los modelos con realización
   geométrica. El modelo finito de C₅ impide una conversión geométrica
   universal que identifique todos los puntos.

La interfaz histórica `hRot1Encodes` sobre entradas externas sigue pendiente.
El [informe de LRAT](LRAT.md) distingue las ejecuciones históricas de las
evidencias de esta versión.

## Reproducción

Usa Python 3.10 o posterior y el compilador indicado por `lean-toolchain`.
Desde la raíz del proyecto, con `lake` en el PATH, ejecuta

```sh
lake --no-ansi --wfail build
python3 tests/check_k_d2_trace.py tests/theta2610 --trace .lake/operations.txt --cnf .lake/original.cnf
lake env lean -DwarningAsError=true --run tests/CheckKDTrace.lean .lake/operations.txt .lake/original.cnf
```

La salida esperada termina con `Total prefix: 324141 clauses.`
Para repetir la revisión del kernel, la comprobación racional de Factor 5 y
las pruebas de los parsers y del ejecutable LRAT, ejecuta

```sh
lake env leanchecker --fresh Db666Verify
python3 tests/verify_factor5_47_38.py
lake env lean -DwarningAsError=true tests/ParserRegressionV3.lean
python3 tests/run_lrat_cli_adversarial_v3.py
```

La compilación del núcleo completó 179 trabajos con el ejecutable de T. La auditoría
anterior del núcleo registró 686 consultas de axiomas.
En 81 consultas del núcleo y 57 de las 2.687 de la capa continua no apareció
ningún axioma. Las demás sólo usaron subconjuntos de `propext`,
`Classical.choice` y `Quot.sound`. Pasaron las 15 pruebas del analizador y
las 10 de la interfaz LRAT. Las pruebas de K, D2, K13, R-III, simetría y triángulos se ejecutan con

```sh
python3 -B tests/check_d2_cut.py tests/theta2610 .lake/cuts.txt
lake env lean -DwarningAsError=true --run tests/CheckD2Cut.lean .lake/cuts.txt
python3 -B tests/check_d2_mutations.py
python3 -B tests/check_d2_fields.py tests/theta2610 .lake/chords.txt
lake env lean -DwarningAsError=true --run tests/CheckD2Fields.lean .lake/chords.txt
python3 -B tests/check_d2_meets.py tests/theta2610 .lake/meets.txt
python3 -B tests/check_d2_arc1.py tests/theta2610 .lake/arc1.txt
python3 -B tests/check_d2_arc2.py tests/theta2610 .lake/arc2.txt
python3 -B tests/check_d2_pairs.py tests/theta2610 .lake/pairs.txt
python3 -B tests/check_k_ports.py tests/theta2610 .lake/k-ports.txt
python3 -B tests/check_k_pairs.py tests/theta2610 .lake/k-pairs.txt
D2_FIELDS=.lake/chords.txt D2_MEETS=.lake/meets.txt D2_ARC1=.lake/arc1.txt \
  D2_ARC2=.lake/arc2.txt D2_PAIRS=.lake/pairs.txt K_PORTS=.lake/k-ports.txt \
  K_DIMACS=.lake/original.cnf K_PAIRS=.lake/k-pairs.txt K_PREFIX=.lake/original.cnf \
  K13_PREFIX=.lake/original.cnf R3_PREFIX=.lake/original.cnf SYM_PREFIX=.lake/original.cnf \
  bash Continuous/check.sh ../mathlib4 --replay
bash tests/check_r3_schoenflies.sh ../mathlib4 --replay
```

La capa continua requiere la [preparación de Mathlib](D2-01.md#reproducción).
También comprueba los [ejemplos de geometría](tests/CheckD2Geometry.lean),
las [ocho pruebas poligonales](tests/CheckD2Polygon.lean), el
[camino en U con radio crítico](tests/CheckD2Bands.lean), las
[pruebas del orden de frontera](tests/CheckD2Ports.lean), la
[regularización de una parábola](tests/CheckD2Regularization.lean), la
[selección de los dos puertos](tests/CheckD2ChordGeometry.lean), los
[ejemplos de consultas dirigidas](tests/CheckD2MeetGeometry.lean) y los
casos del [primer](tests/CheckD2FirstGeometry.lean) y
[segundo bloque de la frontera](tests/CheckD2SecondGeometry.lean).
Con `D2_FIELDS` se cotejan también las [tablas de Lean](tests/CheckD2Tables.lean)
con las 84 orientaciones de corte comprobadas en Θ.
Con `D2_MEETS` y `D2_FIELDS` se verifican los [bloques de campos y consultas](tests/CheckD2Meets.lean).
Con `D2_ARC1` se cotejan los [pares de cuerdas y las consultas de patas](tests/CheckD2Arc1.lean).
Con `D2_ARC2` se comprueba el [segundo extremo junto con las definiciones anteriores](tests/CheckD2Arc2.lean).
Con `D2_PAIRS` se compara la [CNF completa del bucle cuerda-cuerda](tests/CheckD2Pairs.lean)
en el orden de emisión. Los [ejemplos de pares](tests/CheckD2PairGeometry.lean)
se verifican también sin las trazas.
Con `K_PORTS` se comprueban las [comparaciones, K1 y los arcos de K2](tests/CheckKPorts.lean)
en las dos orientaciones. Los [ejemplos de K](tests/CheckKGeometry.lean) son
independientes de la traza. `K_DIMACS` activa el
[cotejo conjunto](tests/CheckKProjection.lean) y guarda la selección en
`.lake/d2/projection.cnf`.
Los [casos de cero a cuatro cruces](tests/CheckKSigns.lean) se compilan
siempre. `K_PAIRS` comprueba [K completo en ambas orientaciones](tests/CheckKPairs.lean).
`K_PREFIX` [coteja directamente](tests/CheckKPrefix.lean) las 324.141 primeras
cláusulas del original y guarda el resultado en `.lake/d2/prefix.cnf`.
Con `K_PREFIX` se ejecuta además el [lector del verificador](tests/CheckSphereLayout.lean)
para comparar el arreglo de cláusulas y comprobar la separación de variables
auxiliares. Las [ocho pruebas de la esfera](tests/CheckSphere.lean) se
ejecutan siempre, al igual que las [siete pruebas de K13](tests/CheckK13Geometry.lean).
`K13_PREFIX` guarda el prefijo ampliado en `.lake/d2/k13.cnf`, valida el
arreglo de cláusulas y ejecuta el [cotejo independiente](tests/check_k13.py).
El [registro de auditoría](Auditoria-k13.txt) incluye la lista de
módulos comprobados y las dependencias de los teoremas consultados.

Se ejecutan 27 regresiones de R-III sobre [el intercambio](tests/CheckR3Geometry.lean),
[el cuadrado](tests/CheckR3Square.lean) y [la realización](tests/CheckR3Realization.lean).
`R3_PREFIX` genera `.lake/d2/r3.cnf` y coteja el resultado con la base archivada.
`SYM_PREFIX` genera `.lake/d2/rot1.cnf` y `.lake/d2/rot1-with-cuts.cnf`.
También activa los [cotejos de triángulos y 83 pruebas unitarias](tests/check_triangle.sh),
la [reproducción de las 39 pruebas locales](tests/check_lrat_batch.sh),
las pruebas de las hojas [277](tests/check_277.sh) y [23](tests/check_23.sh),
el [control de los 64 bloques](tests/check_blocks.sh) y la [prueba compartida del bloque 26](tests/check_26.sh).
La [integración de Schönflies](R3-Schonflies.md#reproducción) incluye
`R3Theorem`, `SymTheorem`, `TTheorem`, `LTheorem`, `QTheorem`, `WTheorem`, `BTheorem` y `C26Theorem`. La [vía anterior de Jordan](R3.md#reproducción) es opcional.

## Procedencia

`RealEncoderCircuit.lean` y `RealEncoderOrder.lean` proceden del puente v3.8.
Se ajustó la ruta de importación del primero en el segundo. La carpeta
`tests/theta2610` incluye el manifiesto original y el subconjunto necesario para
la reproducción. Los archivos de Drive se identifican con estos SHA-256.

| Entrada | SHA-256 |
| --- | --- |
| `lean_db666_verified_src_v3_8.tar.gz` | `be360c29bdad0e611791821bd4e56fd5f266a448fcd69609d107d8c9e5461257` |
| `theta2610_v38_bridge_sources.tar.gz` | `1343fc466fa4f6f78b0fcde2b0c32d296fed987015cada92c2142a35d5b780c9` |
| CNF original descomprimida | `c7a4b13c5db1b4603159ba07ca1bfb73d7e32ee5a1188022a2b93c39e37512f2` |
| Traza de K y D2 regenerada | `0ed9467c7740283c6ab8c52d4dce4b53428a3fbffb17ab69b0d156104cabefa7` |

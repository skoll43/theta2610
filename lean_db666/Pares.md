# D2-06 · Intersección con signo y bucle cuerda-cuerda

**Resultado.** Lean demuestra que la diferencia de los dos indicadores
de arco de una cuerda g respecto de otra f es la intersección con signo
de sus cuerdas intermedias. La prueba construye los cambios de lado
desde las curvas. A partir de ahí, extiende la asignación SAT a cada par
y a todos los cortes del bloque cuerda-cuerda.

El [teorema para la esfera](Continuous/D2PairTheta.lean) y el
[cotejo con el archivo](tests/CheckD2Pairs.lean) usan la misma función
`PairFamily.run`. El cotejo reprodujo **74.686 cláusulas de D2** en el
orden original, incluidos todos los signos e identificadores de variable.

## Qué afirman los teoremas

En el espacio de nombres `Db666.D2Geometry` se pueden consultar estos
resultados.

| Teorema | Alcance |
| --- | --- |
| [`ChordTable.PairBits.independent`](Continuous/D2PairTrace.lean) | Obtiene el cambio de lado de un par independiente a partir de los puertos, los cruces y sus orientaciones. |
| [`PairState.Input.solve` y `preserve`](Continuous/D2PairSolve.lean) | Resuelven un par con las cachés actuales y conservan los valores de todas las variables reservadas y la verdad de las cláusulas anteriores. |
| [`PairOutput.Solved.equation`](Continuous/D2PairSolve.lean) | Demuestra la igualdad entera bajo la asignación extendida. |
| [`ChordTable.cut_extends`](Continuous/D2PairCompilation.lean) | Resuelve la tabla de campos y todos los pares de un corte. |
| [`Concrete.theta_pairs`](Continuous/D2PairTheta.lean) | Permite cualquier lista de cortes, cualquier primer identificador libre desde 1.939 y cualquier prefijo compatible ya satisfecho. |
| [`Concrete.theta_archived_pairs`](Continuous/D2PairTheta.lean) | Fija los cortes y la orientación del archivo, con primer identificador libre 49.771. |
| [`Concrete.theta_order_pairs`](Continuous/D2PairTheta.lean) | Satisface las cláusulas de orden y las de D2 con una sola asignación, dejando libres los valores intermedios destinados a K. |

El punto de partida geométrico es un thrackle continuo en el modelo
concreto de la esfera, una familia plana, la clase `rot1` y la concordancia
de los giros de ambos polos con sus rotaciones. Se usa la
[regularización](Regularizacion.md) para obtener caminos poligonales que
conservan la asignación primaria. El teorema general usa el bit de reflexión
extraído del dibujo. Para la especialización archivada se exige además que
ese bit sea falso. La clase `rot1` por sí sola admite las dos orientaciones.

## El signo desde la geometría

Orientamos cada cuerda de X₁ a X₂. Sea A el arco abierto positivo que va
de X₁(f) a X₂(f). Los resultados [D2-04](Arco1.md) y [D2-05](Arco2.md)
dan b₁ = 1 si X₁(g) pertenece a A y b₂ = 1 si X₂(g) pertenece a A.

| Posición de g respecto de A | b₁ | b₂ | Intersección con signo |
| --- | ---: | ---: | ---: |
| Ambos extremos fuera | 0 | 0 | 0 |
| Ambos extremos dentro | 1 | 1 | 0 |
| Empieza dentro y termina fuera | 1 | 0 | +1 |
| Empieza fuera y termina dentro | 0 | 1 | −1 |

### La frontera del disco exterior

Un trípode consta de tres caminos continuos que parten de un punto y
que, dos a dos, solo se encuentran allí. Su giro permite comparar el
orden local de los brazos con el orden de sus puntas en la frontera.
Aquí las cuerdas están en el **exterior** de la banda. Esta distinción
invierte el orden cíclico en la comparación.

1. [`Tripod.recip_turn`](Continuous/D2ReciprocalTurn.lean) prueba que
   la transformación compleja z ↦ 1/z conserva el giro de un trípode
   que evita el origen. Al transformar el producto de las secantes
   aparece un factor por brazo. Cada factor describe un lazo que se
   contrae acortando el brazo. El levantamiento del logaritmo conserva
   el giro final.
2. [`Tripod.exterior_turn`](Continuous/D2ExteriorTurn.lean) deforma la
   transformación anterior hasta la conjugación dividida por el cuadrado
   de la norma máxima. Cada transformación intermedia es una involución.
   El exterior del cuadrado de radio r pasa al interior del cuadrado de
   radio 1/r y la conjugación invierte el orden de las puntas.
3. [`BandChart.exterior_turn`](Continuous/D2ExteriorTurn.lean) transporta
   el resultado a la frontera real mediante la isotopía de la carta de la
   banda.

### Cuando las cuerdas no se cortan

[`MiddleChord.four_ports`](Continuous/D2PairPaths.lean) demuestra que los
cuatro puertos son distintos. Si las aristas comparten vértice, sus cuerdas
son disjuntas porque incluso los puertos son puntos interiores de las
aristas originales y el vértice compartido queda fuera de ambas cuerdas.

Para dos cuerdas disjuntas, se conectan puntos interiores por un camino
en el [exterior abierto de la banda](Continuous/D2DisjointExterior.lean).
Entre el último contacto con f antes de llegar a g y el primer contacto
con g queda un [camino de conexión](Continuous/D2DisjointTripods.lean).
Desde su inicio se forman dos brazos que siguen f hasta sus extremos.
Un tercer brazo sigue la conexión y luego g. Al variar el punto final
de este brazo de X₁(g) a X₂(g), el giro se conserva. De ahí se obtiene
[`disjoint_sides`](Continuous/D2PairSides.lean) y por tanto b₁ = b₂.

### Cuando las cuerdas se cortan

Dos aristas independientes solo pueden cortarse en su único cruce
transversal. [`inter_iff`](Continuous/D2PairPaths.lean) muestra que ese
punto pertenece a las dos cuerdas exactamente cuando las dos consultas
dirigidas [`meets_chord`](Cruces.md) dan verdadero.

Se forman dos [trípodes](Continuous/D2PairCross.lean) en el cruce con
brazos hacia los dos extremos de f y, por turno, hacia cada extremo de g.
En un entorno del cruce las ramas son rectas. El determinante de sus
[direcciones orientadas](Continuous/D2PairCrossRays.lean) da el signo local.
[`crossing_sides`](Continuous/D2PairSides.lean) traslada ese signo a la
frontera. La identidad obtenida, con φ(b) = 2b − 1, es

```text
b₁ − b₂ = a · φ(δ_f) · φ(δ_g) · φ(s_fg).
```

Aquí a vale 1 si el cruce está en ambas cuerdas. Los dos δ indican si las
cuerdas siguen las orientaciones almacenadas y s_fg da el signo de las
aristas almacenadas en el orden f, g. Para aristas adyacentes se usa la
suma vacía, sin consultar s_fg.

## De la identidad al codificador

[`PairState.step`](Continuous/D2PairStep.lean) sigue el orden de la fuente.
Primero pregunta por los dos puertos. En un par independiente, consulta
la pertenencia del cruce en ambas direcciones, construye la activación
y el producto de signos, y emite la ecuación con un término.

- Las [dos cachés de arco](Continuous/D2PairBanks.lean) y la
  [caché de cruces](Continuous/D2PairMeets.lean) conservan definiciones
  y cotas al avanzar el contador. [`Input.arcs` y `Sound.memberships`](Continuous/D2PairQueries.lean)
  enlazan sus respuestas con las lecturas geométricas.
- Una constante verdadera se puede eliminar de la conjunción. Un literal
  que evalúe a falso sigue siendo un literal. Las [puertas de activación](Continuous/D2PairGates.lean)
  se emiten según la representación de las entradas.
- [`PairXNOR.extend_product`](Continuous/D2PairXNOR.lean) demuestra el
  producto de signos para listas arbitrarias de constantes y literales,
  incluidos los negativos o repetidos. `pair_factors` identifica la
  llamada concreta de tres factores con la lista exacta de puertas XOR
  y el literal de salida de la prueba general.
- El [contrato incremental](Continuous/D2PairInput.lean) preserva los
  índices menores que el siguiente identificador libre. La
  [cota sobre cada literal](Continuous/D2PairBounds.lean) permite repetir
  el paso sin sobrescribir cláusulas anteriores.

[`PairCut.pairs`](Continuous/D2PairLoop.lean) enumera todos los pares f < g
en orden lexicográfico sin repeticiones. Los [21 cortes](Continuous/D2PairFamily.lean)
también están enumerados y demostrados exhaustivos para el orden elegido.
Cada corte reinicia las tres cachés y continúa la numeración anterior.

## Cotejo con la instancia de Θ(2,6,10)

| Familia | Cláusulas |
| --- | ---: |
| Campos de las 330 cuerdas | 2.256 |
| Pertenencia dirigida del cruce | 14.048 |
| Primer indicador de arco | 12.474 |
| Segundo indicador de arco | 12.474 |
| Activaciones AND | 6.228 |
| Productos de signos por XNOR | 14.048 |
| Suma vacía en 354 pares adyacentes | 702 |
| Suma de un término en 2.076 pares independientes | 12.456 |
| **Total** | **74.686** |

De los 2.076 productos de signos, 28 se resolvieron sin XOR, 584 con
una XOR y 1.464 con dos. Se reservaron 13.822 variables, de la 49.771
a la 63.592 inclusive. Con índices de cláusula desde cero, D2 ocupa el
intervalo [249455, 324141).

El [extractor](tests/check_d2_pairs.py) observa el
[codificador original](tests/theta2610/encoder/tk_hybrid_probe.py) y
coteja el prefijo con el archivo DIMACS. El [programa de Lean](tests/CheckD2Pairs.lean)
reconstruye todas las cláusulas en orden, comprueba los operandos y los
identificadores y rechaza 19 alteraciones intencionales. Una segunda
ejecución refleja las rotaciones e invierte cada camino de corte. Se
compara con su propio generador. Solo la primera corresponde al archivo.

Las [nueve pruebas adicionales](tests/CheckD2PairGeometry.lean) cubren
un trípode exterior concreto, los dos signos, los factores repetidos,
la activación, un par adyacente y un par repetido con aciertos en las
tres cachés. La [auditoría](Auditoria-pares.txt) contiene las huellas
y las dependencias de los teoremas.

## Reproducción

Con Lean 4.36.0, [Mathlib 4.36.0](D2-01.md#reproducción) y Python 3,
desde la raíz del proyecto basta con ejecutar

```sh
lake --no-ansi --wfail build
python3 -B tests/check_d2_pairs.py tests/theta2610 .lake/pairs.txt
D2_PAIRS=.lake/pairs.txt bash Continuous/check.sh ../mathlib4 --replay
```

El [README](README.md#reproducción) incluye los controles de las etapas
anteriores. La traza `pairs.txt` tiene SHA-256
`ee49cc80bbbbd53cedd9906787c86bc2870ce0bd416572bce75c0ad570ab5a3e`.
La fuente matemática es la sección D2-06 de `K_proof_checkpoint_v3_8.md`.
Sus huellas y las del codificador constan en [D2-01](D2-01.md).

## Alcance

Lean demuestra la extensión para las cláusulas generadas. La igualdad
con los bytes del archivo se comprueba al ejecutar los programas.
La prueba usa las hipótesis geométricas de la esfera indicadas arriba.
El prefijo que incluye K se puede conservar si ya está satisfecho y
coincide con las primarias geométricas. Queda por construir esa asignación
de K, conectar el modelo y la instancia final y resolver las demás
obligaciones del [proyecto](README.md#obligaciones-pendientes).

D2-07 estudia el bit de lado compartido en la variante cuerda-pata.
El archivo de referencia usa únicamente el bucle cuerda-cuerda.

# Θ(2,6,10) en la esfera · Exclusión de la hoja 277

> Informe de la etapa de 172 hojas. La [formalización posterior](Hoja-23.md) ya excluye la hoja 23 y deja 171.

[Teorema en Lean](External/QTheorem.lean) · [Certificado LRAT](tests/rot1-277/leaf_277.lrat) · [Firmas](tests/audit-277/enunciados.txt) · [Auditoría](Auditoria-277.txt) · [Lista de 172 hojas](tests/audit-277/pendientes.csv)

**La hoja 277 queda descartada a partir de la geometría del dibujo.** La [reducción anterior](Reduccion.md) dejaba 173 hojas. La nueva demostración lleva el recuento a **121 de 293** descartadas, con 26 por K, 55 por D2 y 40 por refutaciones locales. La inexistencia global sigue abierta.

```lean
theorem Concrete.theta_after_277 (U : TopologicalS2Thrackle Concrete.model theta2610SimpleGraph) :
    ∃ p ∈ ThetaT.LBatch.Q.remaining, ∃ a : Assign, ThetaT.Model a ∧ cubeSat a p.2 = true
```

Este enunciado solo toma como argumento el supuesto dibujo. El modelo obtenido satisface la fórmula y los cortes T verificados. Además satisface el cubo de una de las 172 hojas. [La partición](Continuous/QFrontier.lean) demuestra en Lean que se ha quitado exactamente el par formado por el índice 277 y el cubo siguiente, y que no quedan índices repetidos.

```text
-19  87  1917  -96  5  -86  -28  14  15  13
```

## Por qué la contradicción se aplica al dibujo

1. La carta normalizada del dibujo da una asignación que satisface la fórmula completa y otra que satisface las [7.460 cláusulas locales](Continuous/QModel.lean). Ambas conservan los valores de las 1.938 variables primarias leídas en esa carta.
2. [Las diez unidades del cubo son primarias](Continuous/QFrontier.lean). Si la primera asignación satisficiera el cubo, también lo haría la segunda. [La prueba local](Continuous/QProof.lean) deriva una contradicción de las cláusulas y el cubo.
3. [La exclusión](Continuous/QAfter.lean) preserva el modelo de la fórmula completa en las demás hojas. La numeración histórica de todas las puertas K₁,₃ y la condición `inputsOK` siguen fuera de las hipótesis del teorema.

| Familia | Filas citadas | Justificación |
| --- | ---: | --- |
| Orden | 409 | [Posiciones de transitividad](Continuous/QO.lean) |
| K | 2.687 | [Los 18 cortes y sus intervalos](Continuous/QK.lean) |
| D2 | 3.604 | [Los 21 cortes y sus intervalos](Continuous/QD.lean) |
| K₁,₃ | 738 | [Una extensión común para ambos polos](Continuous/QClaw.lean), con 633 grupos de puertas y ecuaciones |
| R-III | 0 | La elección geométrica de la carta sigue utilizando R-III |
| Simetría | 7 | [Proyección de los signos](Continuous/QModel.lean) sobre el bloque de 28 filas |
| T | 15 | [Testigos de paridad](Continuous/QTri.lean) sobre [grafos demostrados iguales a los originales](Continuous/QTriFast.lean) |
| **Total** | **7.460** | [Tabla ordenada](Continuous/QOrigin.lean) verificada como sublista de las fuentes |

La tabla cuenta las filas citadas por el certificado. En Lean, `Q.counts` fija el tamaño total y los de orden, K, D2, K₁,₃ y T. Para simetría se justifica el bloque entero. El cotejo de los índices del archivo da las siete filas utilizadas. Las pistas citan ocho de las diez unidades del cubo. La prueba conserva las diez.

## Una prueba que cabe en memoria

[El verificador](Continuous/LRup.lean) demuestra que toda cláusula obtenida mediante propagación unitaria inversa (RUP) es verdadera bajo cualquier asignación que satisfaga sus premisas. [Cada bloque](Continuous/QSegment.lean) recibe solo las cláusulas que cita. El kernel comprueba que los pares de identificador y cláusula, con sus signos, forman una sublista del historial anterior. Comprueba después las adiciones y conserva sus conclusiones para los bloques siguientes. [El bloque final](Continuous/QStep10.lean) deriva la cláusula vacía.

La prueba se divide en once bloques. El mayor consumo observado al compilar un bloque fue de unos 3,13 GiB de memoria residente. La [prueba de regresión](tests/CheckQSegments.lean) cubre cambios de signo, referencias ausentes, repeticiones, pasos no soportados y un cierre entre dos bloques.

## Cómo se obtuvo el certificado

La entrada es la CNF rot1 de 604.230 cláusulas más las diez unidades de la hoja. Sus 103.139 variables, 604.240 cláusulas y SHA-256 coinciden con el manifiesto. La [ficha histórica](tests/audit-lrat/pendientes.csv) registra 49.215.887 bytes para el LRAT de la 277. El certificado nuevo se generó desde la CNF y ocupa un 99,18 % menos que ese tamaño registrado.

| Etapa | Premisas citadas, incluidas unidades | Adiciones | Pistas | Bytes |
| --- | ---: | ---: | ---: | ---: |
| Antecesores del conflicto inicial | 60.432 | 59.373 | 452.832 | 5.175.387 |
| Ronda r23 | 8.257 | 8.758 | 61.924 | 739.965 |
| Ronda s98 | 7.468 | 4.416 | 67.183 | 619.511 |
| **Certificado final** | **7.468** | **2.218** | **45.832** | **405.602** |

[La búsqueda](tests/q_search.py) usa CaDiCaL y vuelve a resolver subconjuntos de las premisas alcanzadas desde el conflicto. [El compresor](tests/q_share.py) elimina razones innecesarias, sustituye pasos intermedios cuando reduce el coste y comparte derivaciones comunes. El coste suma las pistas, los literales derivados y cuatro veces las adiciones. El certificado final tiene 12.640 literales derivados. [El generador](tests/q_steps.py) numera localmente las filas y corta la prueba usando un límite de 6.800 por bloque, con peso igual a pistas más literales más cinco por adición. Python y CaDiCaL producen candidatos. La validez del teorema se comprueba en Lean.

## Qué se puede reutilizar

* En [37 certificados anteriores](tests/audit-277/otras37.csv), la compresión redujo el total de 1.913.487 a 1.378.131 bytes y de 16.115 a 7.266 adiciones. El comprobador ejecutable aceptó las 37 variantes. Las pruebas ya formalizadas conservan sus certificados anteriores.
* Para la [hoja 23](tests/piloto-23/leaf_23.lrat) reprodujimos un certificado de 1.071.134 bytes con 5.596 adiciones y 121.851 pistas. Pasó `lrat_check_fast` y [la evaluación de LRup.segment](tests/audit-277/ejecucion.txt) con las cláusulas originales. El compresor trata las copias del mismo literal como una sola aparición durante la búsqueda. La comprobación posterior conserva las repeticiones del archivo. Faltan la prueba de las 14.202 premisas desde la geometría y la verificación en el kernel de sus 28 bloques. **La hoja 23 sigue pendiente.**
* Las 40 refutaciones formales usan en conjunto 20.922 filas distintas. De las 7.460 de esta etapa, 1.445 ya aparecían en las anteriores. [El comprobador](tests/q_models.py) valida un [modelo parcial](tests/audit-277/modelos.txt.gz) para cada una de las 172 hojas sobre esa unión y su cubo. Por tanto, cualquier nueva refutación por esta vía tendrá que usar información adicional. Estos modelos parciales dejan abierta la satisfacibilidad de la fórmula completa.

Para concluir la inexistencia, [`Q.of_batches`](External/QTheorem.lean) permite usar cortes T verificados distintos para cada hoja, y `Q.of_files` admite un lote común. Para otras esferas, `SphereRealization.excluded_after_277` pide también una realización geométrica.

## Reproducción

Usar Lean 4.36.0 y el árbol de Mathlib ya compilado indicado en [la auditoría](Auditoria-277.txt). Desde la raíz del proyecto, con las herramientas del [informe de LRAT](LRAT.md), ejecutar lo siguiente.

```sh
sha256sum --check --quiet tests/audit-26/fuentes.sha256
lake --no-ansi --wfail build
python3 -B tests/check_k_d2_trace.py tests/theta2610 --cnf .lake/original.cnf
SYM_PREFIX=.lake/original.cnf bash Continuous/check.sh ../mathlib4 --replay
bash tests/check_r3_schoenflies.sh ../mathlib4 --replay
```

La compilación comprueba los términos cerrados del proyecto. Con `SYM_PREFIX` también se ejecuta [check_277.sh](tests/check_277.sh), que reproduce y coteja 61 fuentes derivadas. Para repetir las comprobaciones rápidas con los módulos ya compilados, ejecutar antes la orden `source` que imprime el último script.

```sh
cnf=.lake/d2/rot1-with-cuts.cnf
bash tests/check_277.sh "$cnf"
Q_CNF="$cnf" lean -j1 -DwarningAsError=true --root=tests tests/CheckQTrace.lean
```

Para reproducir también la búsqueda, usar CPython 3.12 y CaDiCaL 2.1.2 incluido en Lean 4.36.0. La opción `--stop s98` selecciona la ronda que alimenta al compresor. Las fuentes temporales de la hoja 23 quedan aisladas porque sus nombres coinciden con los de la 277.

```sh
cnf=.lake/d2/rot1-with-cuts.cnf
out=$(mktemp -d)
python3 -B tests/q_search.py "$cnf" "$out/search" --stop s98
python3 -B tests/q_steps.py "$cnf" 277 tests/rot1-277/leaf_277.lrat "$out/src" --cnf "$out/277.cnf"
python3 -B tests/q_share.py "$out/277.cnf" "$out/search/s98/leaf_277.lrat" "$out/277.lrat" --checker .lake/build/bin/lrat_check_fast
cmp "$out/277.lrat" tests/rot1-277/leaf_277.lrat
python3 -B tests/q_regression.py "$cnf" "$out/otros" > "$out/otras37.csv"
cmp "$out/otras37.csv" tests/audit-277/otras37.csv
bash tests/piloto-23/replay.sh "$out/piloto" "$(command -v cadical)"
```

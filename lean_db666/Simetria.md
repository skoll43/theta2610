# Θ(2,6,10) · Simetría y base rot1 completa

**Lean demuestra que si existe un thrackle de Θ(2,6,10) en la esfera concreta, la fórmula base de 484.781 cláusulas es satisfacible.** La fórmula generada coincide byte por byte con el archivo de referencia. La etapa de [triángulos](Triangulos.md) justifica las paridades T y la etapa de [LRAT](LRAT.md) reduce a 173 las hojas pendientes.

[Explorar los signos](Simetria.html) · [Teoremas](External/SymTheorem.lean) · [Firmas en Lean](tests/audit-simetria/enunciados.txt) · [Auditoría](Auditoria-simetria.txt)

## Qué está demostrado

```lean
theorem Concrete.theta_sat_rot1
    (U : TopologicalS2Thrackle Concrete.model theta2610SimpleGraph) :
    ∃ a : Assign, ThetaSym.fullPrefix.eval a = true
```

El único dato de entrada es el dibujo. Se construye un representante normal y se obtiene una asignación que coincide con sus 132 signos y 1.806 comparaciones de orden. La versión `SphereRealization.theta_sat_rot1` transfiere el resultado a los modelos abstractos que vienen con una realización geométrica. El [ejemplo de C₅](Esfera.md) explica la importancia de esa condición.

| Bloque | Cláusulas acumuladas | Variables acumuladas | Alcance |
| --- | ---: | ---: | --- |
| Orden, K y D2 | 324.141 | 63.592 | [Elección de la carta](Esfera.md) |
| K₁,₃ | 445.549 | 83.782 | [Ambos polos](K13.md) |
| R-III | 484.753 | 103.130 | [Representante normal](R3-Teorema.md) |
| Simetría | 484.781 | 103.139 | Base completa demostrada |
| Cortes T | 604.230 | 103.139 | [Paridad demostrada y lote cotejado](Triangulos.md) |

## Por qué se pueden imponer las 28 cláusulas

Se intercambian los polos y se recorren al revés los tres caminos de longitudes 2, 6 y 10. Al invertir las dos ramas de un cruce se conserva su signo orientado. A continuación se refleja la carta para recuperar la convención del primer polo. Esta reflexión invierte el signo. El [resultado geométrico](Continuous/SymAction.lean) también describe el cambio del orden de los cruces. Al aplicar la operación dos veces se recuperan las 1.938 lecturas primarias.

Las dos palabras de diez bits que usa el archivo son

```text
X = ( s1,   s2,   s3,   s4,   s5,   s6,   s7,   s8,   s9,   s10)
Y = (¬s19, ¬s18, ¬s17, ¬s16, ¬s15, ¬s28, ¬s27, ¬s26, ¬s25, ¬s24)
```

[`key_table`](Continuous/SymChoice.lean) coteja los índices con la enumeración de signos. La transformación intercambia X e Y. Si X es lexicográficamente menor o igual que Y se conserva la carta. En caso contrario se elige la transformada. Un empate permite ambas. Esta selección precede a R-III porque los movimientos preservan los signos de la carta elegida. [`Reaches`](Continuous/SymRepresentative.lean) registra la elección y el descenso de hasta 508 movimientos. Las comparaciones de orden pueden cambiar durante el descenso.

En una posición activa, una cláusula prohíbe comparar 1 con 0. En cada una de las nueve primeras posiciones otras dos cláusulas obligan a activar la siguiente si hay empate. En total hay 10 + 2 × 9 = 28 cláusulas. Los nueve auxiliares tienen los identificadores 103.131 a 103.139. Una extensión posible marca exactamente los prefijos empatados. Tras la primera desigualdad puede haber otras extensiones válidas.

[`projection`](Continuous/SymClauses.lean) demuestra en ambos sentidos que existe una extensión si y solo si X ≤ Y. [`model_iff`](Continuous/SymPrefix.lean) identifica las dos condiciones adicionales para unas primarias que ya admiten una extensión a K₁,₃. El patrón debe ser normal para R-III y satisfacer la comparación. Esta equivalencia no afirma que todo modelo SAT produzca un dibujo.

## Qué aportan los cortes T

Se recuperaron las [entradas archivadas](tests/theta2610/rot1) y los módulos [TCutVerifyFast](Db666Verify/TCutVerifyFast.lean) y [TCutCliFast](Db666Verify/TCutCliFast.lean) del respaldo v3.13. Los cortes tienen entre 8 y 41 literales y emplean exclusivamente las variables de orden 133 a 1.938. Por ello basta probarlos sobre las primarias del dibujo final.

Cada triángulo define un grafo de ecuaciones binarias. Para una arista del grafo con extremos i, j, se pide que el XOR de los colores de i y j sea el bit calculado a partir del orden de cruces. En todo ciclo cerrado la suma módulo dos de esos bits vale cero, porque cada color aparece un número par de veces. Al suponer falsa una cláusula, el verificador exhibe un ciclo de paridad impar. Esto contradice la existencia de los colores.

| Comprobación | Resultado |
| --- | --- |
| [Reconstrucción de los grafos](tests/check_rot1_tri.py) | 282 triángulos, 55.015 ecuaciones y 145.316 términos. Los 2.493.838 bytes coinciden. |
| [Verificación de los cortes](tests/check_rot1_certificates.py) | 119.449 aceptados con el archivo de testigos y otros tantos al buscar los ciclos desde las mismas cláusulas sin pistas. |
| [Combinación y partición](tests/check_rot1_manifest.py) | Los 293 cubos corresponden al árbol de Lean por índice y orden de unidades. Las 293 CNF coinciden en tamaño y SHA-256 con el manifiesto. |
| [Verificación de las hojas](tests/CheckRot1.lean) | LRAT repetido en las hojas 0 y 1. Ambas admiten además una refutación de un paso. |

### De los tiempos de cruce a las ecuaciones

[`ThetaT.term_iff`](Continuous/TIntervals.lean) interpreta los cuatro tipos de términos del archivo en la carta de un dibujo concreto. En un lado que sale del vértice del triángulo se mira si el cruce ocurre antes de la esquina, o después si se invierte el sentido del lado. En el lado opuesto se mira si el tiempo de cruce está estrictamente entre los tiempos de las dos esquinas.

| Término | Condición medida |
| --- | --- |
| L | El encuentro está en uno de los dos lados incidentes al vértice. |
| X | El encuentro está en el lado opuesto, entre las dos esquinas. |
| A | Se cumple la condición L y se llega al encuentro antes del cruce que termina el prefijo. |
| XA | Se cumple la condición X y se llega al encuentro antes del cruce que termina el prefijo. |

[`row_parity`](Continuous/TIntervals.lean) demuestra que el XOR de los términos válidos de una fila es la paridad del número de encuentros indicados. La lista puede ser vacía. [`checked_rows`](External/SymTheorem.lean) permite usar una descripción de las filas mediante tiempos de cruce y una misma coloración por triángulo para obtener la reducción. La [etapa siguiente](Triangulos.md) construye ambas para todos los grafos generados en Lean.

La obligación geométrica se llama [`ThetaSym.Parity`](External/SymTheorem.lean). Para cada triángulo hay que asignar colores compatibles a los vértices, los cruces residuales y los gérmenes pertinentes. Se requieren 4.191 ecuaciones para extremos de aristas y 50.824 para prefijos que terminan en un cruce. Verificar las reglas locales de cálculo de los bits deja abierta la existencia de una coloración común. [`ThetaT.chart_parity`](External/TTheorem.lean) resuelve esta obligación mediante los cambios de lado en los encuentros transversales de cada prefijo.

## Por qué bastan dos cláusulas para las primeras hojas

Las posiciones se cuentan desde uno. La cláusula 288.131 fuerza la variable 56.932. La 288.125 es `19 ∨ 87 ∨ ¬56932`, así que algún literal de `19 ∨ 87` tiene que ser verdadero. Las hojas 0 y 1 imponen simultáneamente `¬19` y `¬87`. Su tercera unidad, de signo opuesto en cada hoja, resulta irrelevante.

[`blocked_indices`](Continuous/SymPair.lean) verifica en el kernel que esos cubos son exactamente los de índices 0 y 1. [`unsat_of_remaining`](Continuous/SymPair.lean) usa la presencia de las dos cláusulas y las refutaciones restantes. Ambas primeras hojas tienen el mismo SHA-256 de LRAT en el manifiesto. Se reprodujo ese certificado contra cada CNF por separado.

## Alcance de la etapa de simetría

El teorema de la base opera sobre una fórmula definida en Lean. Los cotejos de archivos y las ejecuciones de los verificadores son pruebas ejecutables. Para la fórmula ampliada, `sat_with_cuts` necesita la cota de variables, la verificación de los testigos y `Parity`. La reducción `checked_triangles` conserva como hipótesis la correspondencia con la base analizada, la presencia del par de cláusulas, la verificación del lote T, la paridad geométrica y la insatisfacibilidad de las 291 hojas restantes. La [vía posterior](Triangulos.md) genera directamente la base, deduce la paridad y emplea 83 refutaciones compactas.

La auditoría histórica recoge una ejecución de las 293 refutaciones. En la etapa de simetría se repitieron dos. El paquete incluye ese certificado compartido y el manifiesto completo. Las huellas de las fórmulas por sí solas no prueban insatisfacibilidad.

## Reproducción

Se usa Lean 4.36.0, [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) con sus dependencias compiladas, Python 3.10 o posterior, Bash y GNU patch. El paquete incluye las fuentes de [Schönflies](R3-Schonflies.md#reproducción). Desde la raíz de `lean_db666` se puede ejecutar

```sh
sha256sum -c tests/audit-26/fuentes.sha256
lake --no-ansi --wfail build
python3 -B tests/check_k_d2_trace.py tests/theta2610 --cnf .lake/original.cnf
SYM_PREFIX=.lake/original.cnf bash Continuous/check.sh ../mathlib4 --replay
bash tests/check_r3_schoenflies.sh ../mathlib4 --replay
cmp .lake/original.cnf .lake/d2/rot1.cnf
sha256sum .lake/d2/rot1.cnf .lake/d2/rot1-with-cuts.cnf
```

El script de Schönflies imprime la línea `source` necesaria para importar `SymTheorem`. Para repetir la búsqueda de ciclos sin las pistas, una vez generada la base combinada, se puede ejecutar

```sh
python3 -B tests/check_rot1_certificates.py .lake/d2/rot1-with-cuts.cnf --rediscover
```

La opción `--lrat-dir DIRECTORIO` de ese mismo script exige los certificados históricos `leaf_2.lrat` a `leaf_292.lrat` y comprueba sus huellas antes de invocar el verificador. Las hojas 0 y 1 siempre usan la copia incluida. El [registro de verificación](tests/audit-simetria/formulas.txt) indica el alcance de la etapa de simetría.

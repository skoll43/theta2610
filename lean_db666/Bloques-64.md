# Θ(2,6,10) · De 171 hojas a 64 bloques

[Explorar los bloques](Bloques-64.html) · [Teorema geométrico](External/BTheorem.lean) · [Prueba de optimalidad](Continuous/BMinimum.lean) · [Auditoría](Auditoria-64.txt)

> **Etapa histórica.** La [demostración del bloque 26](Bloque-26.md) completa el piloto descrito aquí. Quedan 63 bloques y 169 hojas.

**Basta refutar 64 bloques para cerrar el problema en la esfera concreta.** Lean 4 demuestra que su unión coincide exactamente con las 171 hojas pendientes. También demuestra que 64 es el mínimo cuando se exige esa igualdad para toda asignación booleana y cada bloque es una conjunción de literales.

El recuento geométrico sigue en **122 hojas descartadas de 293**. La reducción del 62,6 % se refiere al número de refutaciones que se pueden plantear por separado. El tiempo y el tamaño de cada una pueden variar. La inexistencia global sigue abierta.

## Un ejemplo que ahorra trabajo

Las hojas 97 y 117 contienen los mismos siete signos y deciden la variable 1917 en sentidos opuestos. Juntas cubren el bloque 26.

| Caso | Literales, ordenados por variable |
|---|---|
| Hoja 97 | 5, −14, −19, −28, −86, 87, 96, **1917** |
| Hoja 117 | 5, −14, −19, −28, −86, 87, 96, **−1917** |
| Bloque 26 | 5, −14, −19, −28, −86, 87, 96 |
| Unidades utilizadas en la prueba conjunta | 5, −14, −19, −28, 96 |

[Lean demuestra](Continuous/BPair.lean) que el bloque equivale a la unión de las dos hojas y que toda asignación del bloque satisface esos cinco signos. Por tanto, una refutación de los cinco signos sirve para ambos casos. Este paso permite comprobar una única prueba y reutilizar su conclusión. El [certificado](tests/blocks-64/pair.lrat) conserva el orden de unidades empleado al generarlo.

Para medir el efecto usé la misma base de 604.230 cláusulas, CaDiCaL 2.1.2 y 24 rondas de reducción en las tres búsquedas. Los totales se refieren al texto LRAT final.

| Estrategia | Bytes | Adiciones | Pistas |
|---|---:|---:|---:|
| Hoja 97 | 1.416.806 | 7.397 | 162.520 |
| Hoja 117 | 1.205.599 | 6.587 | 135.633 |
| Suma individual | 2.622.405 | 13.984 | 298.153 |
| Prueba compartida | 1.360.492 | 7.094 | 153.531 |
| **Ahorro** | **48,12 %** | **49,27 %** | **48,51 %** |

El [verificador ejecutable](tests/audit-64/pareja.txt) aceptó la prueba de cinco signos y su adaptación al bloque 26 y a las dos CNF originales. Las adaptaciones sirven de control. Almacenar dos copias completas costaría 2.720.984 bytes. El ahorro procede de conservar y justificar una sola prueba. La [comparación reproducible](tests/blocks-64/search/benchmark/README.md) detalla las etapas y los parámetros.

**Estado al terminar esta etapa** — Quedaba por justificar las premisas concretas del certificado conjunto y comprobar las 7.094 inferencias. `B.after_pair` muestra que, una vez establecida esa incompatibilidad para la asignación del dibujo, quedan 63 bloques. La hipótesis sigue explícita. Este piloto no incrementa el contador de exclusiones formales.

## Qué significa que 64 sea el mínimo

Un cubo fija ciertas variables y deja libres las demás. Cada literal positivo exige verdadero y cada negativo exige falso. `cubeSat` interpreta la lista como conjunción. En el proyecto `Clause` es también el tipo de lista usado para las cláusulas de la CNF, que tienen otra interpretación.

1. [Cobertura](Continuous/BForward.lean). Cada una de 169 hojas entra completa en un bloque. Las dos restantes se dividen por una variable y se comprueban ambas posibilidades. La hoja 84 va al bloque 11 si 67 es verdadera y al 9 si es falsa. La 246 va al 61 si 4 es verdadera y al 37 si es falsa.
2. [Inclusión inversa](Continuous/BReverse.lean). Cada bloque contiene un signo opuesto a algún signo de cada una de las 122 hojas excluidas. Como las 293 hojas originales cubren todas las asignaciones, cada asignación de un bloque pertenece a la región pendiente.
3. [Cota inferior](Continuous/BSeparation.lean). Hay 64 asignaciones testigo de esa región. Si un cubo contiene dos de ellas, solo puede fijar valores en los que coinciden. También tiene que contener cualquier mezcla que conserve esas coincidencias. Para cada uno de los 2.016 pares, Lean verifica una mezcla que cae en una hoja excluida. Un cubo contenido en la región pendiente puede cubrir a lo sumo un testigo. [Por tanto hacen falta al menos 64 cubos](Continuous/BPacking.lean).

Los testigos son asignaciones de la tabla booleana. No se presupone que satisfagan la fórmula geométrica. La cota permite literales sobre cualquier variable y se refiere a una **unión exacta**. Cambiar la representación, usar consecuencias de la geometría o admitir cubos que incluyan casos ya descartados abre otras posibilidades.

## Cómo usar el resultado

```lean
theorem Concrete.theta_blocks64 (U : TopologicalS2Thrackle Concrete.model theta2610SimpleGraph) :
    ∃ c ∈ ThetaT.LBatch.B.blocks, ∃ a : Assign, ThetaT.Model a ∧ cubeSat a c = true
```

El único argumento de [este teorema](External/BTheorem.lean) es el dibujo supuesto. `B.of_batches` acepta refutaciones con cortes T verificados por bloque. `B.of_files` usa un mismo lote y archivos numerados del 1 al 64. `B.of_cover` admite otras familias si cubren toda la región pendiente, lo que permite aprovechar certificados con menos unidades. Para transportar el resultado a otros modelos de esfera se requiere una realización geométrica.

La [búsqueda](tests/b_search.py) combina cubos con signos opuestos y elimina términos redundantes. Primero obtiene 303 candidatos y selecciona 64 mediante programación entera. Después restringe los cubos manteniendo la cobertura para reducir los solapamientos. De los 2.016 pares de bloques, 6 se solapan. La minimalidad demostrada corresponde al número de cubos. La optimización del solapamiento es heurística.

La [comprobación exhaustiva](tests/audit-64/catalogo.txt) compara los 8.388.608 valores de las 23 variables del árbol. En ambas descripciones hay 1.918.592 asignaciones pendientes, de las que 81.920 están en varios bloques. El [catálogo](tests/blocks-64/bloques.csv) distingue hojas enteras de intersecciones parciales. La [asignación](tests/blocks-64/asignacion.csv) elige un bloque para cada hoja o rama. Al sumar las columnas del catálogo se pueden contar casos repetidos.

## Reproducción

Desde la raíz del proyecto, con Lean 4.36.0, Python 3.10 o posterior y [Mathlib preparado](D2-01.md#reproducción), se puede repetir la compilación completa.

```bash
sha256sum --check --quiet tests/audit-26/fuentes.sha256
lake --no-ansi --wfail build
python3 -B tests/check_k_d2_trace.py tests/theta2610 --cnf .lake/original.cnf
SYM_PREFIX=.lake/original.cnf bash Continuous/check.sh ../mathlib4 --replay
bash tests/check_r3_schoenflies.sh ../mathlib4 --replay
```

Con los módulos y la CNF ya preparados, ejecutar primero el comando `source` que imprime el último script. El siguiente control regenera las tablas, los separadores y el catálogo, coteja los archivos y verifica el piloto con el ejecutable.

```bash
bash tests/check_blocks.sh .lake/d2/rot1-with-cuts.cnf
lean -j1 -DwarningAsError=true --root=tests tests/CheckBReduction.lean
```

Para generar un DIMACS individual y el archivo incremental de 64 consultas se puede elegir cualquier bloque entre 1 y 64. `bloques.cubes` solo contiene las consultas. `rot1-64.icnf` incorpora la base completa.

```bash
out=$(mktemp -d)
python3 -B tests/b_catalog.py "$out" --block 26 --incremental
python3 -B tests/b_pair.py --out "$out"
.lake/build/bin/lrat_check_fast "$out/block_26.cnf" "$out/block_26.lrat"
```

Opcionalmente, para repetir la búsqueda de la cobertura desde las hojas, se requiere NumPy y SciPy con `milp`. Se probó con SciPy 1.17.0. Los desempates pueden variar entre versiones. La demostración de Lean verifica los datos publicados sin ejecutar el optimizador.

```bash
out=$(mktemp -d)
OPENBLAS_NUM_THREADS=1 python3 -B tests/b_search.py "$out"
cmp "$out/picked.json" tests/blocks-64/picked.json
```

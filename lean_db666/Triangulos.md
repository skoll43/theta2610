# Θ(2,6,10) · Coloración de Jordan y cortes T

[Etapa de LRAT](LRAT.md) · La reducción posterior deja 173 hojas pendientes.
Este informe describe la etapa anterior y conserva sus recuentos.

**La paridad de los triángulos se deduce del dibujo.** Lean prueba que cualquier
thrackle de Θ(2,6,10) en la esfera concreta produciría una misma asignación
para la base rot1 y para todos los lotes de cortes T que acepte el verificador.
La construcción de la asignación es independiente del lote.

[Teoremas](External/TTheorem.lean) · [Enunciados impresos por Lean](tests/audit-triangulos/enunciados.txt) · [Auditoría](Auditoria-triangulos.txt) · [210 hojas al finalizar esta etapa](tests/audit-triangulos/pendientes.csv)

```lean
theorem Concrete.theta_sat_T
    (U : TopologicalS2Thrackle Concrete.model theta2610SimpleGraph) :
    ∃ a : Assign, ThetaSym.fullPrefix.eval a = true ∧ SatisfiesAllTris a ThetaT.graphs ∧
      ∀ ws : List TCutWitness, verifyAllTCuts ThetaT.graphs ws = true →
        (ThetaT.combined ws).eval a = true
```

El resultado tiene una sola entrada geométrica, el supuesto dibujo. La versión
`SphereRealization.theta_sat_T` cubre también modelos abstractos equipados con
una realización geométrica. Se mantiene la [distinción de modelos](Esfera.md).
La inexistencia del dibujo sigue pendiente.

## Por qué las filas comparten un color

1. **Contorno.** Se elige un vértice común a dos aristas y una tercera
   arista independiente de ambas. Desde el vértice se siguen los dos tramos
   hasta sus respectivos cruces con la tercera. El tramo de esta entre
   ambos cruces cierra la curva. La unicidad de los encuentros da la
   simplicidad del [contorno de Jordan](Continuous/TJordan.lean). El vértice
   inicial es el [único vértice del grafo](Continuous/TVertex.lean) que toca el contorno.
2. **Dos lados.** [Schönflies](External/R3Theorem.lean) permite llevar el
   contorno al borde de un cuadrado y tomar las preimágenes de su interior
   y exterior. Las dos [regiones](Continuous/TSeparation.lean) son abiertas,
   disjuntas y tienen por frontera común el contorno. El color de un punto
   fuera de la curva es el bit de pertenencia a la primera región.
3. **Cambio de lado.** En torno a cada [contacto](Continuous/TContacts.lean)
   solo aparece un lado del contorno. En las coordenadas del cruce, ese lado
   coincide localmente con un eje. Las dos mitades de una bola pequeña son
   conexas y ambas regiones se acumulan en el cruce. Por eso [atravesar el
   eje](Continuous/TFlip.lean) cambia el color. Entre contactos, el color se
   mantiene. [La prueba por intervalos](Continuous/TTrace.lean) ordena los
   encuentros y cuenta los cambios, incluido el caso sin encuentros.
4. **Una referencia por nodo.** Para un cruce entre aristas residuales, el
   par de índices se ordena. [`shared_crossing`](Continuous/TColors.lean)
   demuestra que ambas lecturas dan el mismo punto. Si una arista parte del
   vértice del triángulo, se elige un [punto inicial](Continuous/TEvents.lean)
   estrictamente anterior a todos sus cruces. Así se asigna un color a la
   salida sin atribuir color a la frontera. Si la arista termina en el
   vértice del triángulo se omite la fila de extremo.
5. **Ecuaciones.** Para cada [tramo](Continuous/TPath.lean), hasta el extremo
   o hasta el cruce indicado, el XOR de los colores de sus extremos es la
   paridad de sus encuentros con el contorno. Los términos
   [L, X, A y XA](Continuous/TIntervals.lean) calculan esos encuentros.
   [`all_rows`](Continuous/TColors.lean) utiliza la misma coloración en todas
   las filas de un triángulo. Cada triángulo puede elegir sus propios lados.

[`chart_parity`](External/TTheorem.lean) vale para cualquier carta geométrica,
incluso antes de escoger el representante de [simetría](Simetria.md).
La [estabilidad de las ecuaciones](Continuous/TStability.lean) permite
extender las 1.938 variables primarias con los auxiliares SAT sin cambiar
esas paridades. Luego se aplica `verifyAllTCuts_cnf_sound`.

## Un ejemplo del archivo

El primer testigo corresponde al triángulo 86, con vértice 2, aristas 0 y 1
y base 13. Si se falsificaran sus 15 literales, las cinco filas seleccionadas
del ciclo quedarían fijadas así.

| Recorrido | 4 → 56 | 56 → 10 | 10 → 9 | 9 → 55 | 55 → 4 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Cambio de color forzado | 0 | 0 | 1 | 0 | 0 |
| Color de llegada partiendo de 0 | 0 | 0 | 1 | 1 | 1 |
| Color de llegada partiendo de 1 | 1 | 1 | 0 | 0 | 0 |

Se vuelve al nodo 4 con el color opuesto. Como ese nodo tiene un único
color, al menos uno de los 15 literales debe ser verdadero. Esa disyunción
es la primera cláusula añadida a la base, en la posición 484.782 desde uno.

## Qué se comprobó con las entradas reales

| Objeto | Resultado de la ejecución |
| --- | --- |
| [Grafos generados](Continuous/TGraphs.lean) | 282 triángulos, 29.963 nodos, 55.015 filas y 145.316 términos. |
| [Metadatos](tests/CheckTGraphs.lean) | Coinciden los 2.493.838 bytes. Ocho alteraciones deliberadas fueron rechazadas. |
| Tipos de fila | 4.191 hasta extremos y 50.824 hasta cruces. Hay 87 filas sin términos. |
| [Lote de testigos](tests/CheckTCutBatch.lean) | 119.449 cortes aceptados sobre los grafos generados en Lean. Las cláusulas coinciden en contenido y orden. |
| [Base combinada](Continuous/TDatabase.lean) | 484.781 + 119.449 = 604.230 cláusulas sobre 103.139 variables. El lector DIMACS produjo exactamente `ThetaT.generated ws`, incluida la posición vacía inicial. |
| [Árbol](Db666Verify/Theta2610CubeCover293.lean) | 293 fórmulas de hoja, todas con tamaño y SHA-256 acordes al manifiesto. |

Los programas comprueban la correspondencia con los archivos. En particular,
el generador de los grafos parte de las incidencias de Θ(2,6,10) y solo usa
el archivo `.tri` para comparar. El lector de testigos recupera las filas de
cada ciclo y somete el lote completo al verificador de Lean.

## Cómo se reducen las hojas de 293 a 210

El [generador](tests/rot1_unit.py) encontró 83 conflictos por propagación
unitaria, incluidas las hojas 0 y 1. Cada prueba LRAT añade directamente la
cláusula vacía. Las 83 pruebas suman 3.866 bytes y 432 referencias. El
ejecutable de Lean las verificó sobre las fórmulas de cada hoja. El
intérprete de Lean las volvió a comprobar sobre la base generada más
las unidades del árbol. Estos certificados son nuevos.

Solo intervienen **75 cláusulas distintas de la base rot1** y las unidades
de cada hoja. [La tabla compacta](Continuous/TCoreData.lean) guarda sus
índices originales y las pistas renumeradas. El kernel de Lean comprueba
[`Core.checked_count`](Continuous/TCore.lean) por reducción, con
`decide +kernel`. El resultado identifica las 83 hojas resueltas y cuenta
las 210 que siguen en `Core.left`. La lista parte del árbol de Lean. Toda
hoja que carezca de una refutación aceptada queda en la lista.

[`ThetaT.of_core`](External/TTheorem.lean) deduce la inexistencia del
dibujo de tres premisas explícitas.

| Premisa | Estado |
| --- | --- |
| `verifyAllTCuts graphs ws = true` | Comprobada al ejecutar Lean con el archivo de 119.449 testigos. Falta incorporar esa evaluación concreta a la demostración. |
| `Core.present (generated ws) = true` | Comprobada al ejecutar Lean, en los 75 índices originales. Falta la igualdad concreta en el kernel. |
| Insatisfacibilidad de cada hoja de `Core.left` | Esta interfaz dejó 210 hojas. La etapa de LRAT incorpora 37 más. |

La variante `of_core_files` concentra las tres premisas en
`coreAccepted ws files = true`. Exige que cada CNF analizada sea exactamente
la base con las unidades del cubo correcto y que su LRAT termine en
contradicción. La vía anterior `of_accepted` separa solamente dos hojas.
`of_pending` admite colecciones parciales de pasos LRAT.

El manifiesto histórico registra 293 verificaciones y sus huellas. Las
210 trazas históricas pendientes suman 17.019.337.917 bytes y 270.705.891
pasos. Esas cifras explican por qué el número de hojas resueltas es una
mala estimación del tiempo de cómputo ahorrado. El [listado](tests/audit-triangulos/pendientes.csv)
ordena las pendientes por tamaño histórico e incluye los identificadores
originales y las huellas de ambas entradas.

## Reproducción

Usar Lean 4.36.0, [Mathlib en la revisión indicada](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
con sus dependencias compiladas, Bash, Python 3.10 o posterior, gzip y GNU patch.
Las fuentes de [Schönflies](R3-Schonflies.md) se incluyen en el paquete.
Desde la raíz del proyecto, con Mathlib en el directorio hermano, ejecutar

```sh
sha256sum --check --quiet tests/audit-26/fuentes.sha256
lake --no-ansi --wfail build
python3 -B tests/check_k_d2_trace.py tests/theta2610 --cnf .lake/original.cnf
SYM_PREFIX=.lake/original.cnf bash Continuous/check.sh ../mathlib4 --replay
bash tests/check_r3_schoenflies.sh ../mathlib4 --replay
```

La variable `SYM_PREFIX` activa [el cotejo completo de triángulos](tests/check_triangle.sh).
Para repetir solo esa parte, ejecutar la línea `source` que imprime el
último script y luego

```sh
bash tests/check_triangle.sh .lake/d2/rot1-with-cuts.cnf
diff -r tests/audit-triangulos/units .lake/d2/triangles/units
```

Los registros distinguen los [teoremas continuos](tests/audit-triangulos/continuos.txt),
[el puente con Schönflies](tests/audit-triangulos/puente.txt),
[las regresiones](tests/audit-triangulos/regresiones.txt),
[las comprobaciones de archivos](tests/audit-triangulos/formulas.txt)
y [la reproducción con leanchecker](tests/audit-triangulos/replay.txt).

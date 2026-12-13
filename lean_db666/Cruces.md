# D2-03 · Cuándo un cruce está en el interior de una cuerda

**Resultado.** Sea f una de las cuerdas de un corte y sea g otra arista
residual independiente de f. Lean demuestra, sobre las variables primarias
del dibujo y las salidas XOR correctamente definidas, la equivalencia

```text
meets_chord(g,f) = verdadero   ↔   x_fg ∈ C_f ∖ {X₁,f, X₂,f}
```

Aquí x_fg es el único cruce de las dos aristas. En el lado derecho se retiran
ambos extremos de la cuerda. La arista g puede incidir en el centro u del
corte y carecer de cuerda propia. La consulta inversa, cuando está definida,
se refiere al interior de la cuerda de g.

El teorema [`Concrete.theta_meets`](Continuous/D2MeetTheta.lean) reúne
[D2-02](Cuerdas.md) y D2-03. Cubre simultáneamente los cortes de cualquier
lista aceptada por [`MeetBlock.check`](Continuous/D2MeetBlocks.lean). Está
en el espacio de nombres `Db666.D2Geometry`. La [auditoría](Auditoria-cruces.txt)
registra las dependencias de las pruebas.

## Por qué la comparación es estricta

Se parametriza f de la cola a la cabeza. Sean x e y los parámetros de los
encuentros con los brazos e₁ y e₂ del camino v₁ → u → v₂. Sea t el parámetro
de x_fg en f. Cada encuentro pertenece a uno de los dos intervalos
cerrados retirados de f.

1. [`MeetInput.outside`](Continuous/D2MeetOrder.lean) demuestra que la
   altura del cruce es estrictamente mayor que el radio de la banda.
   El punto queda fuera de ambos intervalos, incluida la frontera.
2. [`MiddleChord.between_iff`](Continuous/D2OpenChord.lean) permite entonces
   sustituir la pertenencia a la cuerda abierta por x < t < y o y < t < x.
   La numeración de los encuentros se mantiene al invertir el recorrido.
3. [`Coded.meets_iff`](Continuous/D2MeetCases.lean) conecta los parámetros
   con el [teorema finito de rangos](Db666Verify/D2Chord.lean).
   [`first_eval` y `second_eval`](Continuous/D2MeetOrder.lean) interpretan
   solo las comparaciones que la rama ejecutada necesita.
4. [`MeetInput.literal_iff` y `cached_iff`](Continuous/D2MeetReading.lean)
   demuestran las dos implicaciones entre satisfacer las cláusulas y dar
   la respuesta geométrica correcta. Las primarias deben coincidir con
   las del dibujo. La versión con caché parte de entradas ya interpretadas.

La condición de estar fuera de la banda es esencial. En el [ejemplo
verificado](tests/CheckD2MeetGeometry.lean), los contactos están en 1/4
y 3/4 y la cuerda abierta es (3/8, 5/8). Los parámetros 3/8 y 5/16 están
entre los contactos. El primero es un puerto y el segundo permanece
dentro de la banda. Ambos quedan fuera de la cuerda abierta.

## Las seis ramas de la primera consulta

En la tabla, ord(f,h,k) indica que f cruza h antes que k en su sentido
almacenado. El [código de los literales](Continuous/D2MeetGates.lean)
conserva la polaridad que devuelve `orderLiteral`.

| Modo de f | Condición | Valor devuelto |
| --- | --- | --- |
| `v1v2` | Los encuentros son los extremos de f | Verdadero |
| `v1_tail` | t < y | ord(f,g,e₂) |
| `v1_head` | y < t | ord(f,e₂,g) |
| `v2_head` | x < t | ord(f,e₁,g) |
| `v2_tail` | t < x | ord(f,g,e₁) |
| `mid` | Exactamente una de x < t, y < t | ord(f,e₁,g) ⊕ ord(f,e₂,g) |

Solo `mid` crea una variable y cuatro cláusulas XOR en la primera llamada.
El caso `v1v2` se cubre en la prueba general y se ejercita con un
triángulo y una arista disjunta. La bipartición de Θ impide que aparezca
en la instancia archivada.

## Qué conserva la caché

[`MeetInput.ofEdges`](Continuous/D2MeetInputs.lean) comprueba el dominio
de la clave (g,f). También hay constructores para dos cuerdas y para una
pata incidente en un vértice exterior. Cada corte empieza con una caché
vacía. [`MeetCache.step`](Continuous/D2MeetCache.lean) guarda la constante
o el literal firmado. Un acierto lo devuelve intacto, con el mismo primer
identificador libre y sin emitir cláusulas. La clave (f,g) queda intacta.
Las dos respuestas pueden ser verdaderas a la vez.

- [`run_iff` y `same_literal`](Continuous/D2MeetBatch.lean) permiten
  llamadas repetidas en cualquier orden dentro de un corte.
- [`fresh_sorted` y `run_extend`](Continuous/D2MeetAllocation.lean)
  demuestran que los identificadores reservados son estrictamente
  crecientes y que la extensión de consultas solo cambia sus salidas
  XOR. Otras operaciones pueden reservar identificadores entre llamadas.
- [`MeetBlock.preserve` y `ChordTable.block_iff`](Continuous/D2MeetCompilation.lean)
  conservan una fórmula previa satisfecha con variables anteriores a los
  bloques y leen todas las filas sobre las mismas cuerdas del corte.

## Del dibujo original al código

Se mantienen las hipótesis de la [regularización](Regularizacion.md).
Se usa el modelo concreto de la esfera, una familia plana de los arcos
continuos, la clase `rot1` y las dos comparaciones de giro de los polos
con el bit de reflexión.

Fijada la lista aceptada, la asignación se elige antes de fijar la precisión
de la aproximación y la anchura de la banda. Conserva las 1.938 primarias
y las cláusulas de orden. Para cada precisión positiva hay un representante
poligonal y una cota común de anchura. El resultado vale para todo radio
positivo hasta esa cota.

[`MiddleChord.transport`](Continuous/D2MeetTransport.lean) identifica en
la arista continua original el subarco abierto con los mismos parámetros de
los dos puertos. [`Interprets.original`](Continuous/D2MeetCompilation.lean)
lee el literal en cualquier testigo del cruce de las dos aristas originales.
La banda y el disco se construyen en el representante poligonal. La prueba
usa la correspondencia entre las aristas y no requiere extenderla a un
homeomorfismo de la esfera completa.

## Comparación ejecutable

| Ejecución | Cortes | Llamadas | Aciertos de caché | XOR nuevos | Cláusulas XOR |
| --- | ---: | ---: | ---: | ---: | ---: |
| Θ archivado, cuerda-cuerda | 21 | 4.152 | 0 | 3.512 | 14.048 |
| Θ con el bloque opcional cuerda-pata activado | 21 | 11.900 | 7.664 | 3.584 | 14.336 |
| Triángulo con una arista disjunta | 2 | 8 | 4 | 2 | 8 |
| Total de las tres ejecuciones | 44 | 16.060 | 7.668 | 7.098 | 28.392 |

La segunda ejecución incluye también las llamadas cuerda-cuerda. En 84
consultas, g incide en u. Solo la primera ejecución corresponde a la
fórmula archivada. En ella, las 2.256 cláusulas de los campos de D2-02
y las 14.048 de las consultas de D2-03 suman **16.304 cláusulas**. Están
intercaladas con otras familias dentro de las 74.686 cláusulas de D2.

El [extractor de Python](tests/check_d2_meets.py) observa las llamadas
del [codificador](tests/theta2610/encoder/tk_hybrid_probe.py), contrasta
el prefijo archivado de 324.141 cláusulas y registra los identificadores
reales. La [prueba en Lean](tests/CheckD2Meets.lean) reconstruye las claves
ordenadas desde el grafo y verifica las constantes, los literales, los
argumentos de orden, las cláusulas y la caché. Para la instancia archivada
comprueba también los 21 bloques completos con `MeetBlock.check`. Diez
alteraciones intencionales fueron rechazadas.

La lectura de los archivos y el cotejo con Python son comprobaciones
ejecutables. El teorema de Lean se aplica a listas que pasan el control de
identificadores y de pertenencia al corte. Aún se deben interpretar las
operaciones restantes de K y D2 antes de completar el prefijo.
[D2-04](Arco1.md) demuestra la corrección de `in_arc_e1_pt`, que comprueba
la pertenencia del primer puerto al arco orientado de otra cuerda.
La exclusión de Θ(2,6,10) sigue abierta.

## Reproducción

Con Lean 4.36.0, Python 3.10 o posterior y [Mathlib 4.36.0 preparado](D2-01.md#reproducción),
se ejecutan estos comandos desde la raíz del proyecto.

```sh
lake --no-ansi --wfail build
python3 -B tests/check_d2_fields.py tests/theta2610 .lake/chords.txt
lake env lean -DwarningAsError=true --run tests/CheckD2Fields.lean .lake/chords.txt
python3 -B tests/check_d2_meets.py tests/theta2610 .lake/meets.txt
D2_FIELDS=.lake/chords.txt D2_MEETS=.lake/meets.txt bash Continuous/check.sh ../mathlib4 --replay
```

La referencia matemática es la sección D2-03 de `K_proof_checkpoint_v3_8.md`.
[D2-01](D2-01.md) indica las huellas del documento y del codificador.
La traza `meets.txt` tiene SHA-256
`627bae6dc2fd62381eba05189865d396cac8349b645eaad7f1c8497e60bac330`.

# D2-04 · El primer puerto en el arco abierto

**Resultado.** Para una cuerda f, el codificador consulta si un puerto Q
de la primera parte de la frontera se encuentra en el arco abierto que
va de X₁(f) a X₂(f) en sentido positivo. Lean demuestra que
`in_arc_e1_pt(g,q_kind,t_q,f)` da exactamente ese indicador para un
puerto fielmente descrito y distinto de X₁(f). Las llamadas activas de
los dos bucles satisfacen esa condición.

El teorema [`Concrete.theta_arc1`](Continuous/D2FirstTheta.lean), en
`Db666.D2Geometry`, reúne los campos de las cuerdas de [D2-02](Cuerdas.md),
la consulta de cruces de [D2-03](Cruces.md) y las definiciones de D2-04.
Se parte de arcos continuos en el modelo concreto de la esfera, una familia
plana, la clase `rot1` y las dos comparaciones de orientación en los polos.
La [regularización](Regularizacion.md) produce el representante poligonal.
La asignación común se elige antes de la aproximación y del radio. Conserva
las 1.938 variables primarias y satisface las cláusulas de orden.

## De la frontera al indicador

El primer bloque se recorre en el orden **6 → 7 → 0** y el segundo en
el orden **2 → 3 → 4**. El paso del 7 al 0 queda dentro del primero.
Como X₂(f) pertenece al segundo bloque, Q está en el arco positivo abierto
exactamente cuando viene después de X₁(f) en el primero.

- [`FirstPort`](Continuous/D2FirstPort.lean) identifica la arista y el
  tramo del puerto mediante la pertenencia a los arcos del recorrido
  real. De ahí obtiene su posición entre las 144 posiciones del codificador.
- [`FirstPort.order` y `corner_order`](Continuous/D2FirstOrder.lean)
  interpretan las comparaciones a lo largo de e₁ y la lista de la esquina
  de v₁. Dos aristas distintas que cruzan e₁ tienen rangos distintos,
  incluso si comparten un vértice entre sí.
- [`FirstCall.forward_iff`, `literal_iff` y `cached_iff`](Continuous/D2FirstReading.lean)
  conectan el orden de la frontera con las [seis cláusulas](Db666Verify/D2Intervals.lean).
  Fijadas las primarias y descripciones correctas, se satisfacen las
  cláusulas si y solo si la respuesta coincide con la pertenencia geométrica.

Sea a el banco de X₁(f), b el banco de Q y O la precedencia de f sobre g
en e₁ orientada desde v₁ hacia u. El banco 0 en la tabla significa falso
y corresponde al tramo 6. El banco 1 corresponde al tramo 0.

| X₁(f) | Q | Resultado |
| --- | --- | --- |
| Esquina | Esquina | cv₁[f] < cv₁[g] |
| Esquina | Banco | b |
| Banco | Esquina | ¬a |
| Banco 0 | Banco 1 | 1 |
| Banco 1 | Banco 0 | 0 |
| Banco 1 | Banco 1 | O |
| Banco 0 | Banco 0 | ¬O |

Para dos bancos de aristas distintas, se crea una salida y se emiten seis
cláusulas en el primer acceso. Si los puertos proceden del mismo cruce y son
distintos, los bancos son opuestos y el auxiliar devuelve ¬a directamente.
La [prueba de regresión](tests/CheckD2FirstGeometry.lean) incluye el caso
excluido. Si Q = X₁(f) y a = 0, el atajo devuelve 1 aunque el extremo quede
fuera del arco abierto.

## Los dos bucles del codificador

**Cuerda-cuerda.** El bucle usa f < g. [`FirstBlock.fullPairs`](Continuous/D2FirstPairs.lean)
coteja el orden exacto de los operandos con los de la tabla de cuerdas
y exige que no haya pares repetidos. [`every_pair` y `every_row`](Continuous/D2FirstCompilation.lean)
muestran que cada par tiene una respuesta y que cada respuesta corresponde a
un par válido. Las aristas adyacentes también se incluyen.

**Cuerda-pata.** Una guarda se activa cuando todos sus literales son
falsos. El parámetro de inicio de la pata es el del vértice exterior.
[`first_leg_port`](Continuous/D2FirstLegPort.lean) obtiene un único puerto
de la arista g, incluso si la guarda está inactiva. Cuando se activa,
ese puerto es el primero que se alcanza desde el vértice exterior. El
tramo anterior permanece estrictamente fuera de la banda.

Si g = f y la arista incide en v₂, se llega al puerto opuesto sin guarda.
En el modo `mid`, desde la cola se usa la guarda [¬o] y se exige o = 1.
Desde la cabeza se usa [o] y se exige o = 0. En ambos casos el banco
consultado es el opuesto al de X₁(f). [`FirstLeg.active_iff`](Continuous/D2FirstLeg.lean)
y [`ChordTable.active_ne`](Continuous/D2FirstCallers.lean) justifican
esta condición. Las patas incidentes en u o v₁ siguen otras ramas.

[`LegReading.consumer`](Continuous/D2FirstConsumer.lean) permite sustituir
la respuesta por el indicador geométrico en la ecuación consumidora. Cuando
la guarda está inactiva, su prefijo satisface cada cláusula de esa ecuación.
Las definiciones auxiliares siguen siendo obligatorias y sus salidas conservan
el valor que imponen las seis cláusulas.

## Caché y variables nuevas

La [caché local de e₁](Continuous/D2FirstCache.lean) usa la clave
`(f,t1_f,g,t_q)` con ambos signos. Solo almacena consultas entre dos bancos
de aristas distintas. Una repetición recupera la misma salida y deja
intactos el contador y las cláusulas. La [prueba para listas](Continuous/D2FirstBatch.lean)
permite cualquier número de repeticiones.

[`FirstCache.scheduled`](Continuous/D2FirstAllocation.lean) verifica que
las entradas de una puerta preceden a la salida y admite saltos de
numeración. [`FirstBlock.check`](Continuous/D2FirstBlocks.lean) comprueba
la compatibilidad con las variables de los campos y de las consultas
de cruce, así como la separación entre cortes. La CNF se agrupa por
familia para la prueba y conserva los identificadores reales.

## Cotejo con el archivo

| Ejecución | Cortes | Llamadas reales | Atajos g = f | Puertas nuevas | Cláusulas de D2-04 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Θ archivado | 21 | 2.430 | 0 | 2.079 | 12.474 |
| Θ con cuerda-pata activada | 21 | 11.676 | 588 | 10.069 | 60.414 |

Solo la primera fila corresponde a la instancia archivada. Sus 2.430
consultas incluyen 3 entre esquinas, 225 de esquina a banco, 123 de
banco a esquina y 2.079 entre bancos. En los 21 bloques se cotejaron
**28.778 cláusulas** de las 74.686 de D2. Son 2.256 de los campos, 14.048
de las consultas de cruce y 12.474 del primer arco.

La segunda fila repite el bucle de pares y añade 9.246 consultas de patas.
De los 588 atajos con g = f, hubo 564 con guarda y 24 sin ella. En las
8.868 llamadas con guarda se definieron 7.664 puertas sin ese prefijo.
Las dos ejecuciones dieron cero aciertos naturales de caché. Para ensayar
la reutilización se repitió una consulta al final de cada corte, sin
modificar el archivo ni sus recuentos. Las 42 repeticiones recuperaron
las salidas originales.

El [extractor de Python](tests/check_d2_arc1.py) observa las llamadas del
[codificador](tests/theta2610/encoder/tk_hybrid_probe.py), comprueba la
CNF archivada hasta la cláusula 324.141 y registra las guardas reales.
[El programa Lean](tests/CheckD2Arc1.lean) reconstruye los operandos y
verifica identificadores, polaridades, cláusulas y resultados. Rechazó
14 alteraciones intencionales. El cotejo de archivos es ejecutable.
El teorema general usa bloques que pasan los controles indicados. La
[auditoría](Auditoria-arco1.txt) incluye las dependencias de las pruebas.

## Reproducción

Se usaron Lean 4.36.0, [Mathlib 4.36.0](D2-01.md#reproducción) y Python 3.
Desde la raíz del proyecto, con Mathlib ya preparado, ejecuta

```sh
lake --no-ansi --wfail build
python3 -B tests/check_d2_fields.py tests/theta2610 .lake/chords.txt
lake env lean -DwarningAsError=true --run tests/CheckD2Fields.lean .lake/chords.txt
python3 -B tests/check_d2_meets.py tests/theta2610 .lake/meets.txt
python3 -B tests/check_d2_arc1.py tests/theta2610 .lake/arc1.txt
D2_FIELDS=.lake/chords.txt D2_MEETS=.lake/meets.txt D2_ARC1=.lake/arc1.txt \
  bash Continuous/check.sh ../mathlib4 --replay
```

La referencia matemática es la sección D2-04 de `K_proof_checkpoint_v3_8.md`.
Las huellas del documento y del codificador figuran en [D2-01](D2-01.md).
La traza `arc1.txt` tiene SHA-256
`2ac0372cbc9f3daff77f25020bf97aa2b98c4531e55d37152221e95c4509a12e`.

**Continuación.** [D2-05](Arco2.md) demuestra la lectura de `in_arc_e2_pt`.
El puerto consultado pertenece al segundo bloque y debe preceder a X₂(f)
para quedar en el arco. Allí se reúnen ambas lecturas en una asignación.

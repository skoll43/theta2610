# D2-05 · El segundo puerto en el arco abierto

Para una cuerda f y un puerto Q del segundo bloque, Lean demuestra que
`in_arc_e2_pt(g,q_kind,t_q,f)` devuelve verdadero si y solo si Q pertenece
al arco abierto positivo de X₁(f) a X₂(f). El puerto debe estar descrito
correctamente y ser distinto de X₂(f). Los llamadores satisfacen esta
condición siempre que la ecuación que usa la respuesta esté activa.

El teorema [`Concrete.theta_arc2`](Continuous/D2SecondTheta.lean) reúne
los [campos de cuerdas](Cuerdas.md), las [consultas de cruce](Cruces.md)
y los indicadores del [primer extremo](Arco1.md) y del segundo. Usa un thrackle
continuo en la esfera concreta, una familia plana, `rot1` y las dos
comparaciones de orientación en los polos. Para cualquier lista aceptada
por `SecondBlock.check`, da una misma asignación para todos los cortes.
La elige antes de fijar la precisión de la [regularización](Regularizacion.md)
y la anchura de la banda. Conserva los valores de las 1.938 variables
primarias y satisface las cláusulas de orden.

## Por qué se invierte el orden

La frontera positiva pasa por **6 → 7 → 0**, luego por 1 y después por
**2 → 3 → 4**. X₁(f) está en el primer bloque y X₂(f) en el segundo.
Dentro del segundo, Q pertenece al arco exactamente cuando **Q precede
a X₂(f)**. La comparación es estricta.

El bucle de pares conserva f < g. La comparación a lo largo de e₂ usa
`ord_along(e2, sig2, g, f)`, que lee primero g y luego f. Llamemos O a
su valor. El tramo 2 sigue el orden desde u hacia v₂, el 3 recorre la
esquina y el 4 invierte el orden. El bit de banco vale 1 en el tramo 2
y 0 en el 4. Para aristas distintas la tabla queda así.

| Q ↓ / X₂(f) → | Tramo 2 | Esquina 3 | Tramo 4 |
| --- | --- | --- | --- |
| Tramo 2 | O | 1 | 1 |
| Esquina 3 | 0 | cv₂[g] < cv₂[f] | 1 |
| Tramo 4 | 0 | 0 | ¬O |

[`SecondPort`](Continuous/D2SecondPort.lean) identifica la arista y
la posición de un puerto real. [`SecondPort.order`](Continuous/D2SecondOrder.lean)
interpreta el literal de orden aun cuando f y g sean adyacentes.
[`SecondCall.forward_iff`, `literal_iff` y `cached_iff`](Continuous/D2SecondReading.lean)
pasan de esa posición a la respuesta del codificador.

Si ambos puertos son de banco y g ≠ f, la primera consulta reserva una
variable z. Sean a el bit de X₂(f) y b el de Q. Las seis cláusulas
determinan de forma única el valor

```text
z = (¬a ∧ b) ∨ (a ∧ b ∧ O) ∨ (¬a ∧ ¬b ∧ ¬O).
```

[`six_clauses` y `clauses_transfer`](tests/CheckD2SecondGeometry.lean)
prueban la correspondencia con D2-04 para cualesquiera literales con signo.
Se intercambian los dos primeros literales de cada cláusula y se toman
las cláusulas de D2-04 en el orden **2, 1, 3, 4, 5, 6**.
La [caché local](Continuous/D2SecondCache.lean) usa la clave
`(f,t2_f,g,t_q)`, incluidos los signos. Repetir la consulta recupera
la misma salida sin reservar otra variable ni emitir cláusulas.

## Cuándo se puede usar el atajo para g = f

El bucle cuerda-cuerda solo consulta aristas distintas. En la variante
cuerda-pata se puede preguntar por el otro puerto del mismo cruce.
Si Q ≠ X₂(f), los bancos son opuestos y el retorno directo `-t2_f`
es correcto. La prueba [`coincident_counterexample`](tests/CheckD2SecondGeometry.lean)
muestra la necesidad de esta condición. Cuando ambos puntos coinciden
en el tramo 4, el atajo devuelve 1 y el arco abierto excluye el punto.

Una guarda activa tiene todos sus literales falsos. Cuando g incide en
v₁, la consulta del segundo brazo se hace sin guarda. Si g cruza ambos
brazos, o indica que g cruza primero e₁ al ir desde la cola a la cabeza.

| Vértice exterior de g | Guarda de la ecuación | Se activa con | Banco consultado |
| --- | --- | --- | --- |
| Cola | [o] | o = 0 | s₂ |
| Cabeza | [¬o] | o = 1 | ¬s₂ |

[`SecondLeg.one_active`](Continuous/D2SecondLeg.lean) demuestra que para
cada extremo exterior de una arista de la tabla de cuerdas queda activa
exactamente una de las dos consultas. [`second_leg_entry`](Continuous/D2SecondLegPort.lean)
identifica su primer contacto con la banda cuando corresponde a e₂.
[`second_active_ne`](Continuous/D2SecondCallers.lean) demuestra la
distinción de puntos. [`SecondLegReading.consumer`](Continuous/D2SecondConsumer.lean)
permite sustituir la respuesta por el indicador geométrico en la ecuación.
Si la guarda está inactiva, cada cláusula de esa ecuación ya contiene un
literal verdadero. Las cláusulas de definición de los auxiliares siguen
siendo obligatorias.

## Los dos indicadores en una sola asignación

[`SecondBlock.check`](Continuous/D2SecondBlocks.lean) verifica que
las salidas nuevas respetan las dependencias y preservan las cláusulas
anteriores. La prueba agrupa las cláusulas por familia y conserva los
identificadores que aparecen intercalados en el codificador.
[`SecondBlock.fullPairs`](Continuous/D2SecondPairs.lean) compara la lista
de consultas con la enumeración de pares de la tabla y descarta duplicados.

Para cada par f < g, si se verifican las dos listas completas,
[`ChordTable.InterpretsSecond.both_ports`](Continuous/D2SecondCompilation.lean)
entrega las dos respuestas con las mismas filas de cuerda y el mismo arco.
La primera indica si X₁(g) está en el arco de f. La segunda hace lo propio
con X₂(g). El resultado vale para pares independientes y adyacentes.

## Cotejo con el codificador

| Ejecución | Cortes | Consultas reales de e₂ | Atajos g = f | Puertas nuevas | Cláusulas de D2-05 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Θ archivado | 21 | 2.430 | 0 | 2.079 | 12.474 |
| Θ con cuerda-pata | 21 | 11.676 | 588 | 10.069 | 60.414 |
| Θ con camino y rotaciones invertidos | 21 | 2.430 | 0 | 2.079 | 12.474 |

Solo la primera fila corresponde al archivo de referencia. Contiene
3 pares de esquinas, 155 con X₂(f) en la esquina y Q en un banco,
193 en el caso inverso y 2.079 entre bancos. Los dos recorridos del
bucle cuerda-cuerda coinciden par a par. Las **41.252 cláusulas**
cotejadas de las 74.686 de D2 se desglosan en 2.256 para los campos,
14.048 para cruces, 12.474 para el primer indicador y 12.474 para el segundo.

La variante con patas añade 9.246 consultas. De los 588 atajos, 564
llevaban guarda y 24 eran incondicionales. En las 8.868 consultas con
guarda se emitieron 7.664 definiciones sin ese prefijo. Las tres ejecuciones
dieron cero aciertos naturales de caché. Se añadió una repetición por corte
y ejecución, fuera de los recuentos. Las 63 reutilizaron el resultado.

El [extractor](tests/check_d2_arc2.py) observa las llamadas reales de
[`tk_hybrid_probe.py`](tests/theta2610/encoder/tk_hybrid_probe.py) y
coteja el prefijo archivado de 324.141 cláusulas. El [programa de Lean](tests/CheckD2Arc2.lean)
reconstruye las consultas, los órdenes y los identificadores, compara los
literales y rechaza 14 alteraciones intencionales. El cotejo de archivos
es ejecutable. El teorema general cuantifica sobre los bloques aceptados
por los controles descritos arriba.

## Reproducción

Con Lean 4.36.0, [Mathlib 4.36.0](D2-01.md#reproducción) y Python 3,
ejecuta desde la raíz del proyecto

```sh
lake --no-ansi --wfail build
python3 -B tests/check_d2_fields.py tests/theta2610 .lake/chords.txt
lake env lean -DwarningAsError=true --run tests/CheckD2Fields.lean .lake/chords.txt
python3 -B tests/check_d2_meets.py tests/theta2610 .lake/meets.txt
python3 -B tests/check_d2_arc1.py tests/theta2610 .lake/arc1.txt
python3 -B tests/check_d2_arc2.py tests/theta2610 .lake/arc2.txt
D2_FIELDS=.lake/chords.txt D2_MEETS=.lake/meets.txt D2_ARC1=.lake/arc1.txt \
  D2_ARC2=.lake/arc2.txt bash Continuous/check.sh ../mathlib4 --replay
```

La [auditoría](Auditoria-arco2.txt) registra los 238 módulos y las 802
consultas de axiomas. La referencia matemática es D2-05 de
`K_proof_checkpoint_v3_8.md`. Las huellas del documento y del codificador
figuran en [D2-01](D2-01.md). La traza `arc2.txt` tiene SHA-256
`bacd15b21b14f9fa02d331587853ac865cb7637a986b25a35e0ad434e000e605`.

**Continuación.** [D2-06](Pares.md) demuestra que la diferencia de los dos
indicadores es la intersección con signo de un par de cuerdas y extiende
la asignación al bucle cuerda-cuerda de todos los cortes.

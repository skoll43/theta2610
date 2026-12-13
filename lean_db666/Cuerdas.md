# D2-02 · Extremos y orientación de la cuerda intermedia

**Resultado.** En cada corte de Θ(2,6,10), para cada arista residual que
no incide en el vértice central, Lean obtiene una única pareja ordenada de
puertos que limita la cuerda intermedia. Una vez fijadas las variables
primarias del dibujo, las cláusulas de los campos de la cuerda se cumplen
si y solo si los literales describen esos extremos y su sentido de recorrido.

El punto de entrada es [`Concrete.theta_chords`](Continuous/D2ChordTheta.lean)
en el espacio de nombres `Db666.D2Geometry`. Usa el modelo concreto de la
esfera y las mismas hipótesis que [`Concrete.theta`](Continuous/D2ConcreteTheta.lean).
Se da una familia plana de los arcos continuos, la clase `rot1` y la
compatibilidad de los giros de los dos polos con el bit de reflexión.
La [regularización](Regularizacion.md) construye el representante poligonal.

Para una lista de filas y un primer identificador libre de al menos 1.939,
la asignación conserva las 1.938 primarias, satisface las cláusulas de
orden y las definiciones de esas filas. Se elige **antes** de fijar la
precisión de la aproximación. Para cada precisión hay un representante y
una cota positiva que sirve para todos los cortes. Para cada anchura
positiva bajo esa cota, todas las cuerdas de cada corte se leen en una
misma parametrización de su frontera.

## Qué puerto se elige

El camino se orienta de v₁ hacia u y de u hacia v₂. Los dos contactos de f
se numeran por los brazos e₁ y e₂. Si sus parámetros son x e y, el puerto
del primer encuentro es el que tiene parámetro estrictamente entre x e y.
Esa misma condición aplicada al segundo encuentro selecciona su puerto.
Así se descartan los dos puertos exteriores cuando ambos encuentros son
cruces. Los intervalos pueden aparecer en cualquier orden sobre f.

Por ejemplo, con encuentros en 1/4 y 3/4 y dos intervalos retirados
[1/8, 3/8] y [5/8, 7/8], la cuerda va de 3/8 a 5/8. Si se intercambian
las etiquetas de los encuentros se recorre de 5/8 a 3/8. El [ejemplo en
Lean](tests/CheckD2ChordGeometry.lean) verifica los cuatro puntos de nivel,
la unicidad de los puertos interiores y ambos recorridos.

- [`PlanarDrawing.DirectBand.middle_ports`](Continuous/D2FacingPorts.lean)
  demuestra existencia y unicidad con una condición puramente geométrica.
- [`MiddleChord.proper`, `starts`, `ends` e `image`](Continuous/D2ChordTables.lean)
  identifican el subarco de f y los dos puntos de la frontera.
- [`ChordReading`](Continuous/D2ChordReading.lean) expresa la pertenencia a
  los tramos de la frontera y la monotonía del parámetro de f. El dato
  geométrico determina una única fila.
- [`ChordTable.row_iff` y `read_iff`](Continuous/D2ChordEncoding.lean)
  dan las dos implicaciones para una fila y para una lista. Incluyen
  las posiciones de los dos puertos entre las 144 del codificador.
  [`MiddleChord.inArc`](Continuous/D2ChordTables.lean) permite consultar
  el orden cíclico con los mismos extremos.

## Los seis modos del codificador

s₁ y s₂ son los signos de cruce corregidos según el sentido del camino.
En `mid`, o indica que e₁ se encuentra antes que e₂ en la orientación
almacenada de f. La cola es el inicio de esa orientación.

| Modo | `x1_kind` | `x2_kind` | `t1` | `t2` | `delta` |
| --- | --- | --- | --- | --- | --- |
| `v1v2` | v₁ | v₂ | None | None | cola de f = v₁ |
| `v1_tail` | v₁ | e₂ | None | s₂ | 1 |
| `v1_head` | v₁ | e₂ | None | ¬s₂ | 0 |
| `v2_head` | e₁ | v₂ | ¬s₁ | None | 1 |
| `v2_tail` | e₁ | v₂ | s₁ | None | 0 |
| `mid` | e₁ | e₂ | o ⊕ s₁ | ¬(o ⊕ s₂) | o |

Cuando `t1` vale `None`, el primer extremo está en la esquina del tramo 7.
Para `t2` la esquina corresponde al tramo 3. Un literal presente indica
el banco izquierdo si es verdadero y el derecho si es falso. Los tramos
son 0 y 6 en e₁, y 2 y 4 en e₂. [`Realizes.corners`](Continuous/D2ChordEncoding.lean)
caracteriza las dos esquinas directamente por los extremos del recorrido.
El bit `delta` indica si el recorrido del primer puerto al segundo avanza
en la orientación almacenada de f. El factor entero asociado es 2δ − 1.

La [tabla de literales](Continuous/D2ChordGates.lean) y la
[lectura de los encuentros](Continuous/D2EncounterFields.lean) cubren
los seis modos. [`ChordInput.no_two_corners`](Continuous/D2ChordEncoding.lean)
demuestra que en Θ el modo `v1v2` es imposible. Tanto v₁ como v₂ tienen
color opuesto al de u en la bipartición y por ello no están unidos.

## Variables auxiliares y alcance

[`ChordInput.forCut`](Continuous/D2ChordInputs.lean) enumera exactamente las
aristas admisibles en orden creciente y sin repeticiones. Solo `mid`
consume dos identificadores consecutivos y ocho cláusulas, con la segunda
salida XOR negada al leerla. [`alloc_owner`](Continuous/D2ChordAllocation.lean)
demuestra qué fila produce cada variable. [`ChordTable.cut`](Continuous/D2ChordEncoding.lean)
extiende una asignación que concuerda con el dibujo y conserva cualquier
CNF ya satisfecha cuyos identificadores estén por debajo del primero libre.

Las definiciones de las cuerdas forman un bloque por corte. El codificador
intercala otras operaciones entre bloques. El cotejo ejecutable usa el
primer identificador real de cada bloque. La prueba de D2-02 deja pendiente
interpretar esas operaciones y completar las lecturas de K y D2.

**[D2-03](Cruces.md).** [`MiddleChord.queries`](Continuous/D2ChordTables.lean)
relaciona la pertenencia al subarco con una consulta de rangos. D2-03
vincula el literal dirigido `meets_chord(g,f)` con la pertenencia del
cruce al interior de esa cuerda, incluso si g carece de cuerda propia.
La exclusión completa de Θ(2,6,10) sigue abierta.

## Reproducción y controles

Con Lean 4.36.0, Python 3.10 o posterior y [Mathlib v4.36.0 preparado](D2-01.md#reproducción),
desde la raíz del proyecto se ejecutan los siguientes comandos.

```sh
lake --no-ansi --wfail build
python3 -B tests/check_d2_fields.py tests/theta2610 .lake/chords.txt
lake env lean -DwarningAsError=true --run tests/CheckD2Fields.lean .lake/chords.txt
D2_FIELDS=.lake/chords.txt bash Continuous/check.sh ../mathlib4 --replay
```

[La extracción](tests/check_d2_fields.py) registra las llamadas del
[codificador original](tests/theta2610/encoder/tk_hybrid_probe.py) y comprueba
el prefijo de 324.141 cláusulas contra el archivo DIMACS.
[La prueba finita](tests/CheckD2Fields.lean) reconstruye las cabeceras y
las filas, comprueba las tablas de verdad locales y rechaza siete
alteraciones. [La segunda prueba](tests/CheckD2Tables.lean) ejecuta
`forCut`, `alloc`, `bits` y `batchCNF` de la prueba geométrica sobre los
84 cortes de Θ y compara los literales y las cláusulas en orden.

| Muestra | Cortes | Cuerdas | Filas mid | XOR | Cláusulas XOR | Asignaciones locales |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Θ archivado | 21 | 330 | 282 | 564 | 2.256 | 9.120 |
| Otras orientaciones de Θ | 63 | 990 | 846 | 1.692 | 6.768 | 27.360 |
| Triángulo sintético C₃ | 6 | 6 | 0 | 0 | 0 | 6 |
| Total | 90 | 1.326 | 1.128 | 2.256 | 9.024 | 36.486 |

En los 21 cortes archivados también hay seis patas en u que se excluyen de
la tabla. Los casos C₃ prueban las dos orientaciones de `v1v2`. La comparación
con Python es ejecutable. El teorema general está en Lean y usa como
entrada una lista de filas. El [registro de esta etapa](Auditoria-cuerdas.txt)
contiene las huellas de aquella versión y las consultas de axiomas.
La [auditoría actual](Auditoria-arco1.txt) incluye D2-03 y D2-04.

La fuente matemática es la sección D2-02 de `K_proof_checkpoint_v3_8.md`.
Las huellas del documento y del codificador figuran en [D2-01](D2-01.md).
La traza `chords.txt` tiene SHA-256
`82c414f4c088daf18d4b40bfd7e57973465395390adfb8242aa7ce07a8c46e77`.

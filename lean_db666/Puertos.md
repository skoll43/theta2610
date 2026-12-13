# D2-01 · Los puertos y el orden de la frontera en Lean 4

**Resultado para Θ(2,6,10) en `rot1`.** Lean demuestra que en la banda del
camino original hay un recorrido de la frontera que sitúa cada puerto en
el interior del tramo previsto. Cada incidencia terminal aporta un puerto
y cada cruce con el camino aporta dos, uno por banco. La comparación
`cwStrictBetween` da el mismo resultado que recorrer la frontera entre dos
marcas. También se cubren consultas con marcas repetidas.

La correspondencia matemática ya estaba en los apartados 4 a 6 de D2-01
del documento `K_proof_checkpoint_v3_8.md`. Este trabajo formaliza el paso
desde las [bandas métricas](Bandas.md) a esa correspondencia.

## Cómo usar el resultado

El punto de entrada es [`Db666.D2Geometry.theta_marked_bands`](Continuous/D2MarkedTheta.lean).
Se pueden prescribir entornos para los contactos de cada corte. Se obtienen
un radio local ρ y una cota δ, con 0 < δ < ρ. Para **todo** radio 0 < r ≤ δ
y **todo** corte se obtiene `MarkedCut`. La versión `theta_all_marked`
omite la elección previa de entornos.

| Campo de `MarkedCut` | Garantía |
| --- | --- |
| `localize` | Disco adaptado, disco complementario, componentes, cuerdas y separación de los contactos. |
| `stars` | Unicidad de las salidas terminales y comparación angular con las rotaciones. |
| `banks` | Los dos puertos de un cruce tienen signos opuestos. Toda elección de puntos más próximos sobre el camino conserva los códigos. |
| `ports` | Cada puerto solicitado por un cruce o una incidencia terminal existe y es único. |
| `chart` | Una parametrización horaria de la frontera y una lectura simultánea de los ocho tramos y las posiciones finitas. |

Para utilizar `chart`, si `cut : MarkedCut C c ρ r`, el siguiente fragmento
extrae los datos de la frontera dentro de una prueba.

```lean
obtain ⟨A, w, u, p, same, seams, read⟩ := cut.chart
obtain ⟨tour, positions⟩ := read C.bandPrimary (fun _ _ => rfl)
```

Los valores de `w` de 0 a 8 delimitan una vuelta de 2π. Para cada puerto
`x`, el punto `A.trace (u x)` es exactamente `P.edgePath x.f x.z`. Su
posición entera es `p x`. La elección de `w`, `u` y `p` se conserva para
toda extensión de las 1.938 variables primarias.

## Qué orden se verificó

La orientación del plano se fija con las comparaciones en los polos. El
recorrido va en sentido horario alrededor de la banda, con el disco
complementario a la izquierda. Estos son los tramos para el camino
v₁ → u → v₂.

| Tramo | Parte | Lectura | Posiciones reservadas |
| ---: | --- | --- | ---: |
| 0 | Banco izquierdo de e₁ | `ordAlong` directo | 36–53 |
| 1 | Sector superior de u | Primera lista de `splitCornerU` | 54–71 |
| 2 | Banco izquierdo de e₂ | `ordAlong` directo | 72–89 |
| 3 | Esquina de v₂ | `cv2` horario | 90–107 |
| 4 | Banco derecho de e₂ | `ordAlong` inverso | 108–125 |
| 5 | Sector inferior de u | Segunda lista de `splitCornerU` | 126–143 |
| 6 | Banco derecho de e₁ | `ordAlong` inverso | 0–17 |
| 7 | Esquina de v₁ | `cv1` horario | 18–35 |

La numeración de [`D2Intervals.position`](Db666Verify/D2Intervals.lean)
empieza en el tramo 6 para que el paso 7 → 0 quede dentro del primer bloque.
Se reservan 18 posiciones por tramo. El mapa de los puertos a las 144
posiciones es inyectivo y admite huecos. En este grafo hay a lo sumo
una salida residual en u y dos por esquina exterior.

Los lemas [`Tour.banks`, `Tour.hub`, `Tour.first` y `Tour.last`](Continuous/D2PortTour.lean)
prueban la pertenencia al tramo. `Tour.order_bank` compara dos puertos
reales mediante el literal correspondiente. `Tour.covered` identifica
todos los puntos de aristas que están en la frontera. [`Tour.no_seam`](Continuous/D2PortAgreement.lean)
excluye que cualquier arista pase por una unión entre tramos.

## Por qué funciona en una banda curva

La cuestión geométrica consiste en transportar el orden local hasta la
frontera. Una parametrización arbitraria del disco podría invertirlo.
La formalización lo controla con tres puertos a la vez.

1. Se ordenan sus contactos según el parámetro del camino. Desde el
   contacto central se sigue el camino hasta cada contacto y después la
   rama residual hasta su puerto. [`BandPortAt.tripod`](Continuous/D2BandTripod.lean)
   demuestra que las tres ramas solo se encuentran en el origen común.
2. Para dos ramas f y g se considera el vector g(t) − f(1 − t) normalizado
   por su valor inicial. El producto complejo para los tres pares cíclicos
   recorre un camino de 1 a −1 sin pasar por cero. [`Tripod.turn_invariant`](Continuous/D2TripodTurn.lean)
   demuestra que el valor final del logaritmo continuo que parte de cero
   se conserva al deformar el trípode. El signo de su parte imaginaria
   [lee el orden de las tres direcciones iniciales](Continuous/D2TripodGerm.lean).
3. El [pegado de bandas](Continuous/D2BandIsotopy.lean) proporciona una
   deformación por homeomorfismos desde la identidad. En el cuadrado inicial
   se puede contraer el trípode hacia el centro prolongando sus extremos
   radialmente, sin que se corten las ramas. Así [`BandChart.median`](Continuous/D2TripodBoundary.lean)
   identifica el orden en la frontera con el de las direcciones iniciales.
4. Si los contactos son distintos, decide el lado del contacto central.
   Si coinciden dos, decide el orden de la esquina o el lado de salida
   del cruce. Las cotas de grado de Θ(2,6,10) excluyen tres puertos distintos
   en un solo contacto. [`BandChart.encoder_cw`](Continuous/D2CyclicPorts.lean)
   cubre todas las permutaciones de los tres puertos.
5. Se elige el inicio de la vuelta antes de la primera marca y se separan
   los tramos en los huecos entre las marcas. [`BandChart.marked`](Continuous/D2PortArc.lean)
   permite tramos vacíos. Finalmente [`Tour.same_order`](Continuous/D2PortAgreement.lean)
   demuestra la equivalencia con `cwStrictBetween`. [`SameOrder.inArc`](Continuous/D2MarkedTheta.lean)
   la especializa a `D2Intervals.inArc` cuando se identifican las tres
   posiciones de los bloques de extremos.

## Alcance y siguiente obligación

Se suponen `ParameterizedEdges`, `ExactArcs`, una realización poligonal
común `PlanarDrawing`, cruces transversales interiores a segmentos afines
(`CrossBlocks`), las dos condiciones de rotación `Poles` y `rot1`.
El resultado no requiere una proyección creciente ni una carta que
enderece cada corte. La orientación demostrada es la de esas coordenadas
compatibles con las rotaciones. La [regularización en la esfera](Regularizacion.md)
obtiene el representante y los bloques transversales desde el modelo
concreto. Para Θ se comparan los dos giros en los polos con la permutación
especificada. La interfaz abstracta por sí sola admite modelos finitos.

[D2-02](Cuerdas.md) selecciona en cada intervalo de encuentro el puerto
que limita la cuerda intermedia y lo relaciona con los campos de
`chords[f]`. Tras la selección de extremos,
quedan pendientes la instancia completa de `Slit2DiskData`, las lecturas
auxiliares de la traza y la exclusión de Θ(2,6,10) en Lean.

## Reproducción

Se usaron Lean 4.36.0 y Mathlib v4.36.0. La [preparación de Mathlib](D2-01.md#reproducción)
incluye los recubrimientos complejos y el levantamiento de homotopías.
Desde la raíz del proyecto se ejecutan los siguientes comandos.

```sh
lake --no-ansi --wfail build
bash Continuous/check.sh ../mathlib4 --replay
```

En la etapa de puertos se compilaron y revisaron con `leanchecker` 137 módulos continuos.
Las 311 consultas de aquella versión de `D2Audit` solo registraron
`propext`, `Classical.choice` y `Quot.sound`. Las [pruebas de puertos](tests/CheckD2Ports.lean)
incluyen un trípode con una rama quebrada, la inversión del giro, los
ocho tramos, el paso de 7 a 0 y los empates. El [registro de auditoría](Auditoria-puertos.txt)
contiene las huellas de las fuentes y la salida de las consultas.

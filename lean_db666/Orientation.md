# D2-01 · Compatibilidad de signos, rotaciones y puertos

**Resultado del 12 de diciembre de 2026.** El teorema
[`Db666.D2Geometry.theta_oriented`](Continuous/D2ThetaRead.lean) vincula los
puertos geométricos de Θ(2,6,10) con los literales de la asignación primaria
en la clase `rot1`. La prueba es condicional. Requiere parametrizaciones
fieles y cartas orientadas con los datos locales que se precisan abajo.

La conclusión utiliza un único patrón de cruces, un único factor de escala
vertical M > 0 y una única cota δ > 0 para todos los cortes ordenados.
Para todo radio 0 < r ≤ δ, la misma asignación satisface las 15.288 cláusulas
de orden y sus literales de signo y orden describen los puertos reales.
Las lecturas permanecen válidas en toda extensión que conserve las variables
primarias 1 a 1.938.

## Qué hipótesis se eliminaron

### Uniones entre tramos

La versión inicial pedía `Straight.Fits` y admitía que un puerto coincidiera
con la unión de dos tramos. Ahora se parte de una carta `Straight` y se
multiplican todas las ordenadas por M.

Para una rama radial de dirección (u,v), con v distinto de cero, basta
M > |u|/|v| para situarla estrictamente dentro del cono de la esquina.
Una rama horizontal que se separa del camino sólo puede salir por el lado
exterior de un extremo. La finitud de los contactos permite elegir M antes
de elegir r. El cambio conserva los signos de las ordenadas y multiplica
los determinantes por M.

[`Straight.strict_scale`](Continuous/D2Normalize.lean) obtiene los conos
estrictos. [`Straight.normalized_cut`](Continuous/D2Unique.lean) garantiza
que todo puerto evita los ocho puntos de unión y pertenece a un solo tramo.
[`CutDisk.terminal_port_unique`](Continuous/D2Terminal.lean) demuestra que
el puerto terminal es independiente del intervalo elegido.

### Un signo en un corte y un signo en todo el dibujo

Si el arco visita ambos semiplanos arbitrariamente cerca del encuentro,
la dirección radial de cada rama determina un único signo de entrada.
[`switch_of_alternates`](Continuous/D2Alternates.lean) demuestra esto sin
recibir el signo como dato. [`Straight.local_signed_cut`](Continuous/D2Coherence.lean)
extiende los signos de un corte y conserva los de los pares residuales.

Hay una razón precisa para fijar una orientación común.
[`BankContact.no_common_signs`](Continuous/D2Reflection.lean) demuestra que,
si existe un contacto interior, una carta y su reflejo vertical no pueden
leer la misma tabla de signos. El reflejo conserva el camino enderezado y
la posición de los encuentros, e intercambia los bancos superior e inferior.

Para comparar cortes se toman dos vectores salientes en un mismo marco
orientado por cruce. `Frames.sign f e` calcula si su determinante es
positivo. [`Frames.antisymm`](Continuous/D2Frames.lean) prueba la antisimetría.
La condición `Compatible` exige que las dos direcciones se relacionen con la
carta del corte mediante una matriz de determinante positivo. Admite escalas
positivas arbitrarias a lo largo de la rama. A partir de esa condición y del
cambio de semiplano, [`Compatible.reads`](Continuous/D2Coherence.lean) identifica
la lectura de la carta con la del marco común, corrigiendo el sentido del
brazo cortado.

### De los ángulos a las listas

En cada extremo se expresa el rayo de referencia como el semieje positivo
horizontal. El determinante y el semiplano determinan el orden horario
[`RayCW`](Continuous/D2CapOrder.lean). La coordenada `capKey` recorre los tres
lados de la esquina. El teorema `capKey_lt_iff` identifica ambos órdenes.
En el extremo derecho se aplica antes un medio giro.

| Elemento | Conclusión sobre los puertos |
| --- | --- |
| Esquinas v₁ y v₂ | [`CapStar.ports`](Continuous/D2CapStar.lean) identifica la comparación de claves de posición con la comparación de índices en `cornerListCW`. |
| Vértice común u | [`HubStar.split_ports`](Continuous/D2HubStar.lean) identifica las dos listas de `splitCornerU` con los tramos 1 y 5. [`HubRays.top_order` y `bottom_order`](Continuous/D2HubOrder.lean) dan abscisas crecientes arriba y decrecientes abajo. |
| Bancos 0, 2, 4 y 6 | [`SignedCut.sgnAlong`](Continuous/D2Signed.lean) identifica la entrada y la salida. [`Ordered.ordAlong`](Continuous/D2TimeOrder.lean) compara las abscisas de los puertos de dos encuentros del mismo brazo. La lectura horaria invierte los bancos inferiores. |
| Los 36 dardos de Θ(2,6,10) | [`origSigmaFin_rotation_iff`](Db666Verify/D2ThetaRotation.lean) demuestra que en `rot1` hay un único bit de reflexión global que reproduce todos los sucesores. |

[`simultaneous_oriented`](Continuous/D2Rotations.lean) reúne las tres
estrellas, las lecturas de bancos y las propiedades del disco para toda
la familia de cortes.

## Hipótesis de la etapa de orientación

- `ParameterizedEdges` y `ExactArcs` relacionan caminos y predicados de arco.
- Para cada corte se necesita una carta `Straight`. En el caso concreto
  [`GraphPath.straight`](Continuous/D2Shear.lean) construye la carta por
  la cizalla (x,y) ↦ (x,y−h(x)). Este caso requiere una representación inicial
  del camino como gráfica continua con la parametrización prescrita,
  pendientes afines locales a cada lado del encuentro y ramas residuales
  localmente radiales. Se permiten pendientes laterales diferentes.
- Se necesita justificar que cada cruce visita ambos semiplanos y que los
  marcos de cruce se transportan con orientación positiva (`Compatible`).
  [`StarDirections`](Continuous/D2Stars.lean) exige que las listas de las
  estrellas sean el orden antihorario de los rayos locales salientes.
  La estructura abstracta `TopologicalS2Thrackle` registra permutaciones de
  dardos. Faltan las propiedades geométricas que relacionan esas permutaciones
  con los rayos de una superficie orientada.

La [etapa poligonal](Polygonal.md) construye las cartas y prueba su coherencia
cuando se dispone de un dibujo poligonal y de certificados de enderezamiento.
La [construcción por bandas](Bandas.md) prescinde de esos certificados para
los discos, las cuerdas y las comparaciones locales. La [lectura de la
frontera orientada](Puertos.md) conecta esas comparaciones con los arcos
reales y la numeración finita para Θ(2,6,10).
[`theta_monotone`](Continuous/D2CommonRefinement.lean) da una construcción
por interpolación si existe una proyección creciente de cada camino, con
movimientos preliminares opcionales y pliegues que evitan los cruces.
Queda pasar del modelo abstracto a esas hipótesis geométricas.

## Enlace con el prefijo SAT

[`pattern_eq`](Continuous/D2Prefix.lean) prueba que sustituir los tiempos
reales por rangos enteros conserva todo el patrón booleano de
`EdgeOrderAndSignData`. La igualdad cubre también las comparaciones de
índices que el codificador no utiliza.

[`oriented_prefix`](Continuous/D2Prefix.lean) aplica esa igualdad a la
extensión de la asignación. Exige `valid` y `readings` para la traza.
Queda justificar las lecturas geométricas de las operaciones auxiliares,
en particular el enlace con `Slit2DiskData`. Por tanto siguen abiertos
el certificado completo de `hRot1Encodes` y la exclusión de Θ(2,6,10).

## Cómo verificarlo

La [guía de reproducción](D2-01.md#reproducción) indica cómo obtener el
compilador y la caché de Mathlib 4.36.0. Con Mathlib en la carpeta vecina,
desde la raíz del proyecto se ejecuta

```sh
lake --no-ansi --wfail build
bash Continuous/check.sh ../mathlib4 --replay
python3 -B tests/check_d2_cut.py tests/theta2610 .lake/cuts.txt
lake env lean -DwarningAsError=true --run tests/CheckD2Cut.lean .lake/cuts.txt
python3 -B tests/check_d2_mutations.py
```

El script continuo incluye [ejemplos concretos en Lean](tests/CheckD2Geometry.lean).
Se comprueban dos trayectorias verticales con bancos 6 → 0 y 2 → 4, cambio
de coordenadas con determinante positivo, eliminación de un empate mediante
escala 2, recorridos de las esquinas y una estrella de seis rayos.

Las pruebas del codificador utilizan las listas de rotación del teorema
sobre los 36 dardos. Hay 21 cortes de la instancia archivada y 63 variantes,
más seis casos sintéticos del triángulo. En cinco copias alteradas se detectó
exactamente la primera fila errónea al cambiar un sector, el tipo de contacto,
un signo, un orden y una dirección de cuerda. El [README](README.md) documenta
la comparación separada de las 324.141 cláusulas del prefijo.

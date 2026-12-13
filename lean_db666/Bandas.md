# D2-01 · Discos y bandas sobre el camino original

**Resultado.** En el modelo poligonal, Lean verifica los puntos 1 y 2 del
enunciado D2-01 de `K_proof_checkpoint_v3_8.md`. Para cada corte se obtienen
el vecindario adaptado, el disco complementario, los intervalos de encuentro
y las cuerdas intermedias. El [resultado posterior sobre los puertos](Puertos.md)
verifica el punto 3 para Θ(2,6,10) en `rot1` con las hipótesis allí indicadas.

## La elección simultánea

Sea A el camino de v₁ a u y de u a v₂. Se fija un entorno abierto alrededor
de cada punto p donde una arista residual toca o cruza A. El teorema
[`PlanarDrawing.adapted_windows`](Continuous/D2AdaptedWindows.lean)
permite elegir dos números **ρ > δ > 0**, comunes a todos los cortes.

* Dentro de cada corte, los discos cerrados de radio ρ de puntos distintos
  son disjuntos, caben en los entornos prescritos y evitan las aristas que
  no pasan por su centro. Las ramas que concurren en u comparten disco.
* Para cada **0 < r ≤ δ**, la banda N de puntos a distancia a lo sumo r
  de A contiene A en su interior. Evita los vértices exteriores y los
  cruces entre aristas residuales. Se contempla el conjunto prohibido vacío.
* Para cada arista residual f y contacto p, la intersección de f, N y el
  disco cerrado de p es exactamente el subarco de encuentro. Ese subarco
  cabe incluso en el disco abierto. Todos los puntos de f dentro de N
  pertenecen a uno de estos subarcos.

[`PlanarDrawing.all_bands`](Continuous/D2DirectBand.lean) da la versión
sin entornos prescritos. En ambos resultados se cuentan componentes conexas
de la intersección geométrica. Hay una componente terminal con un único
puerto si f incide en u. En los demás casos hay dos componentes y queda
entre ellas una cuerda embebida en el disco complementario que solo toca
su frontera en los dos extremos distintos.

### Hipótesis

Se parte de un thrackle topológico con aristas parametrizadas
([`ParameterizedEdges`](Continuous/ContinuousCrossingOrder.lean)) y la
condición [`ExactArcs`](Continuous/D2SimplePath.lean), que identifica los
puntos declarados de cada arco con sus extremos o su interior.
[`PlanarDrawing`](Continuous/D2Planar.lean) da un único homeomorfismo de
la superficie a la compactificación del plano por un punto, con todas las
aristas poligonales y finitas en esas coordenadas.
La [regularización](Regularizacion.md) permite aplicar este resultado al
representante poligonal que se obtiene en la esfera concreta. Para situar
la banda sobre el dibujo continuo inicial faltaría extender a toda la
esfera el homeomorfismo de las uniones de aristas.

Los discos y las cuerdas no requieren proyección creciente, cizallas,
condiciones de ángulo en los cruces ni pruebas de orientación en los polos.

## Cómo se prueba que la banda es un disco

Se usa la norma máximo de ℝ × ℝ. Sus bolas cerradas de radio positivo
son cuadrados, que son discos topológicos. El nivel del punto del infinito
es 1 y en el plano se usa la distancia al camino truncada en 1. Para los
radios de la construcción, esa truncación preserva la banda y su interior.

1. [`D2Spine`](Continuous/D2Spine.lean) concatena las dos aristas en el
   sentido del corte y demuestra que el camino es poligonal e inyectivo.
   [`D2ChainNodes`](Continuous/D2ChainNodes.lean) lo subdivide y separa
   las bandas de segmentos no consecutivos por compacidad.
2. La [banda de un segmento](Continuous/D2Capsule.lean) se obtiene
   desplazando un disco a lo largo de él. Dos bandas consecutivas son
   convexas y comparten un entorno del vértice de unión.
3. [`attach_solid`](Continuous/D2Glue.lean) construye un homeomorfismo
   del plano que amplía una banda hasta su unión con la siguiente.
   Usa las funciones de Minkowski de ambas y modifica cada rayo desde
   un punto interior común. Deja fijo cualquier compacto prescrito disjunto
   de la banda nueva. Así se conservan las bandas anteriores al último
   segmento en la [inducción](Continuous/D2ChainDisk.lean).
4. [`Polyline.tube_pair`](Continuous/D2TubeDisk.lean) transporta a la vez
   el disco cerrado y su interior. En la esfera, N y el complemento de su
   interior son discos cerrados. La frontera común es el nivel exacto r.
5. [`Polyline.distance_rise`](Continuous/D2BandRise.lean) demuestra el
   crecimiento estricto de la distancia al salir de un encuentro por una
   rama residual. La [separación del resto de la arista](Continuous/D2BandLevel.lean)
   excluye componentes espurias para anchuras suficientemente pequeñas.

## El orden de los puertos

Para Θ(2,6,10), [`theta_adapted_bands`](Continuous/D2BandReadings.lean)
combina las conclusiones anteriores con `rot1`, cruces transversales en el
interior de bloques afines (`CrossBlocks`) y las dos condiciones de orden
en los polos (`Poles`). Recupera la rotación de los 36 dardos y una misma
asignación primaria que satisface las 15.288 cláusulas de orden.
Las tres comparaciones siguientes valen para todos los cortes con la misma
cota de anchura.

| Comparación | Qué demuestra Lean |
| --- | --- |
| [Signos](Continuous/D2BandSigns.lean) | Los dos puertos de cada cruce están en lados opuestos de la tangente orientada. El determinante de entrada corresponde a `sgnAlong` y el de salida a su negación. |
| [Orden sobre A](Continuous/D2BandOrdAlong.lean) | Para cruces distintos sobre un mismo brazo, cualquier elección de puntos más cercanos en A da parámetros distintos cuyo orden coincide con `ordAlong`. |
| [Rotaciones](Continuous/D2BandStars.lean) | En una rama terminal el vector al puerto es un múltiplo positivo de la dirección saliente. Sustituir la dirección por ese vector preserva la comparación angular local. |

**Del disco al recorrido.** [`Eight`](Continuous/D2Eight.lean) da ocho tramos
compactos y conexos de la frontera. Los consecutivos se tocan en un único
punto y los demás son disjuntos. A partir de las comparaciones locales,
[`theta_marked_bands`](Continuous/D2MarkedTheta.lean) elige una división
que sitúa cada puerto en su tramo y conserva el orden de la frontera.

| Tramos | Recorrido de la frontera en Θ(2,6,10) |
| --- | --- |
| 0, 1, 2, 3 | Banco izquierdo de e₁, sector superior en u, banco izquierdo de e₂, esquina de v₂. |
| 4, 5, 6, 7 | Banco derecho de e₂ en sentido inverso, sector inferior en u, banco derecho de e₁ en sentido inverso, esquina de v₁. |

La [prueba mediante trípodes](Puertos.md) explica este paso.
Quedan por construir `Slit2DiskData` y las lecturas auxiliares de la traza.
La exclusión de Θ(2,6,10) sigue abierta en Lean.

## Una prueba que distingue los métodos

[El camino en U](tests/CheckD2Bands.lean) une (0,0), (1,0), (1,1) y (0,1).
Una proyección lineal estrictamente creciente tendría que aumentar tanto
en la dirección horizontal como en su opuesta. Lean demuestra que eso es
imposible y que `DiskPair` vale para **todo 0 < r < ½**.

En r = ½, el punto (0,½) está a distancia ½ del camino y es interior a
la banda cerrada. Falla la identificación de la frontera con el nivel
exacto. El ejemplo justifica el cuidado con la anchura y deja abierta la
forma topológica del conjunto cerrado a ese radio.

## Verificación

Se añadieron 26 módulos a la etapa de [cartas poligonales](Polygonal.md).
En esa etapa, los 101 módulos pasaron la compilación estricta y la revisión
del kernel. Las 216 consultas de la auditoría de esa versión solo registraron
`propext`, `Classical.choice` y `Quot.sound`.
El [registro](Auditoria-bandas.txt) incluye las huellas de las fuentes y
la salida de las consultas. La [preparación de Mathlib](D2-01.md#reproducción)
incluye `Mathlib.Analysis.Convex.Gauge`. Con esas dependencias, ejecuta
desde la raíz del proyecto

```sh
lake --no-ansi --wfail build
lake env leanchecker --fresh Db666Verify
bash Continuous/check.sh ../mathlib4 --replay
```

El [README](README.md) detalla las comprobaciones independientes del
codificador y la comparación de las 324.141 cláusulas del prefijo archivado.

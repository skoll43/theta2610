# Θ(2,6,10) · Del dibujo al prefijo SAT con Reidemeister III

**Lean 4 demuestra que si hay un thrackle de Θ(2,6,10) en la esfera concreta del proyecto, existe una asignación que satisface las primeras 484.753 cláusulas.** El teorema usa el movimiento R-III sobre dibujos continuos y conserva los 132 signos de una carta con el primer polo normalizado.

```lean
theorem theta_sat_r3 (U : TopologicalS2Thrackle model theta2610SimpleGraph) :
    ∃ a : Assign, R3.fullPrefix.eval a = true :=
  R3.sat U
```

El [módulo final](External/R3Theorem.lean) está en el espacio de nombres
`Db666.D2Geometry.Concrete` para este teorema y en `Db666.R3` para los lemas.
Los [enunciados impresos por Lean](tests/audit-r3-final/enunciados.txt)
permiten consultar las hipótesis exactas. La prueba de la implicación
usa únicamente los axiomas estándar de Lean.

[Explorar la compresión](R3-compresion.html) · [Movimiento local](R3-diagrama.svg) · [Auditoría](Auditoria-r3-final.txt)

## Cómo encajan las seis ramas

Un triple libre consta de tres aristas que se cruzan por parejas y cuyos
dos cruces mutuos son consecutivos sobre cada arista. La [primera aplicación
de Schönflies](R3-Schonflies.md) alinea los lados completos de su cara vacía.
Todavía puede haber curvas complicadas justo después de cualquiera de los
tres cruces.

1. **Corregir cada cruce.** Se toman [coordenadas de cruce](Continuous/R3PlaneAxes.lean)
   y se [ajustan sus parámetros](Continuous/R3AxisClock.lean) para que las
   dos semirrectas que van por los lados queden fijas punto por punto.
   Para localizar la corrección, se [abre el ángulo](Continuous/R3Wedge.lean)
   y se aplica Schönflies a la [franja entre dos contornos](Continuous/R3HalfPatch.lean).
   El homeomorfismo coincide con el ajuste en la parte pequeña y con la
   identidad fuera de la grande. Se hace lo mismo en el otro semiplano.
2. **Combinar las correcciones.** En las coordenadas del modelo se asigna
   a cada vértice la región abierta de puntos más próximos a él que a los
   otros dos. Las tres regiones son disjuntas. [La composición](Continuous/R3Simultaneous.lean)
   conserva los lados y corrige las seis ramas a la vez. Lejos de los
   vértices, [el criterio de pertenencia a una recta](Continuous/R3OpenSides.lean)
   vale en un entorno de cada punto de la cara cerrada.
3. **Obtener un solo cuadrado de trabajo.** Primero se [endereza la parte
   superior de la plantilla](Continuous/R3StraightModel.lean). En estas
   coordenadas las tres rectas son y = x, y = −x e y = 1. La [compresión](Continuous/R3Squeeze.lean)
   fija el triángulo y conserva la pertenencia a cada recta. Por
   [compacidad](Continuous/R3Compress.lean), alguna escala positiva lleva
   todo el cuadrado al entorno donde los tres criterios son exactos.
   Las otras quince aristas y todos los vértices originales quedan fuera.
4. **Elegir los cortes.** La [preimagen del trazo](Continuous/R3Window.lean)
   sobre cada arista es un único intervalo cerrado. Sus extremos dan los
   seis cortes. Los sentidos de recorrido se deducen de las parametrizaciones.
   Con estos datos ya existe un [sitio para el reemplazo](Continuous/R3Realization.lean).
5. **Recuperar la formulación con dos radios.** Una
   [expansión radial](Continuous/R3SquareFrame.lean) lleva el triángulo al
   cuadrado unidad y fija el borde del cuadrado de radio 4. La primera y
   última visita de cada arista al cuadrado de radio 4 [coinciden con los
   cortes anteriores](Continuous/R3FitWindow.lean). Hay un radio exterior
   mayor que 4 que sigue excluyendo las otras aristas y los extremos.
   La [nueva carta](Continuous/R3FramedAlignment.lean) conserva todas las
   marcas iniciales del triángulo. De aquí se obtienen `Extensions`,
   `Straightening` y `FitAtMinimum` [de forma directa](Continuous/R3Straightening.lean).

**La elección de los cortes es parte de la prueba.** Se puede fijar de
antemano la identificación de los tres lados en la plantilla superior.
El cuadrado y sus seis cortes se eligen después. El resultado no exige que
funcione cualquier sexteto fijado de antemano.

### Por qué la compresión es reversible

Para z = (x,y), las coordenadas baricéntricas son (y−x)/2, (y+x)/2 y
1−y. Su suma es uno. Para definir P(z), se reemplazan las negativas por
cero y se divide por la nueva suma. Así P(z) está en el triángulo y P
fija cada punto del triángulo. Para ε positivo se toma

**Hε(z) = P(z) + ε · (z − P(z)).**

Las coordenadas negativas se multiplican por ε, las positivas por un
factor común positivo y las nulas se conservan. En consecuencia,
P(Hε(z)) = P(z) y la inversa es H con escala 1/ε. Cada una de las tres
rectas se describe anulando una coordenada. La escala cero solo se usa
para el argumento de compacidad. En la [visualización](R3-compresion.html)
se puede examinar también ese límite.

## Qué cambia en el dibujo

![La tercera arista pasa de un lado al otro del cruce de las diagonales](R3-diagrama.svg)

| Teorema en `Db666.R3` | Conclusión |
| --- | --- |
| `extend_alignment` | La colocación inicial de los lados se prolonga a las seis ramas para una elección compatible de cortes. |
| `free_extensions` y `free_site` | Tras elegir una carta del mismo dibujo que conserva los datos primarios, se obtiene la geometría necesaria para el reemplazo. |
| `free_redraw` y `free_flip` | Cada triple libre admite el intercambio geométrico en ambos sentidos. Cambian exactamente las tres comparaciones mutuas. |
| `minimum_normal` | Un patrón dibujable de potencial mínimo entre los que tienen los mismos signos satisface la condición de R-III. |
| `normal_representative` | Hay un patrón dibujable normal alcanzable en a lo sumo 508 pasos orientados y con los mismos signos. |
| `normalized_chart` | Una carta real del dibujo final y la asignación SAT coinciden en las 1.938 variables primarias. |
| `sat_same_signs` | Se pueden conservar los 132 signos de la carta inicial orientada. Sus órdenes de cruce pueden cambiar. |

La [normalización](R3.md) disminuye el potencial en una unidad en cada
paso. Al final pueden quedar inversiones bloqueadas. La prueba no requiere
unicidad del representante ni una secuencia de longitud exactamente 508.

## Hasta dónde llega la reducción

El prefijo generado por Lean tiene 103.130 variables. Las 39.204 cláusulas
de R-III siguen a las 445.549 de [K13](K13.md). El lector de Lean cotejó
el prefijo con el DIMACS archivado. La reconstrucción independiente de
Python coincidió byte por byte. Este cotejo es una prueba ejecutable
separada del teorema sobre la fórmula generada.

La etapa de [simetría](Simetria.md) ya añade las últimas 28 cláusulas.
El representante se escoge antes de normalizar el dibujo. La [prueba de paridad T](Triangulos.md)
deduce la coloración de Jordan. Queda incorporar las evidencias concretas
para concluir la reducción.

## Reproducción

Usar Lean 4.36.0 y [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
en la revisión indicada, con sus dependencias compiladas. El paquete
incluye las fuentes necesarias de [Schönflies](R3-Schonflies.md#reproducción)
y el parche de compatibilidad. Desde la raíz del proyecto, con Python 3.10
o posterior, Bash y GNU patch, ejecutar

```sh
lake --no-ansi --wfail build
python3 -B tests/check_k_d2_trace.py tests/theta2610 --cnf .lake/original.cnf
R3_PREFIX=.lake/original.cnf bash Continuous/check.sh ../mathlib4 --replay
bash tests/check_r3_schoenflies.sh ../mathlib4 --replay
sha256sum .lake/d2/r3.cnf
sha256sum -c tests/audit-26/fuentes.sha256
```

El último script de Lean imprime una línea `source` que configura
`LEAN_PATH` para importar `R3Theorem`. La [auditoría](Auditoria-r3-final.txt)
distingue las comprobaciones de esta etapa de las ya realizadas sobre
las dependencias. El [registro de axiomas](tests/audit-r3-final/puente.txt)
incluye el teorema principal.

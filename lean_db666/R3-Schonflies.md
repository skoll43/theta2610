# Θ(2,6,10) · El triángulo vacío y sus seis ramas

**Lean demuestra que los tres lados completos de cualquier triángulo libre
se pueden identificar, punto por punto, con los de la plantilla de R-III.**
La región triangular abierta queda vacía. Hay seis extremos distintos donde
cortar las aristas, con margen para separar toda la operación de las otras
quince aristas. El [teorema completo](R3-Teorema.md) prolonga esta
identificación a seis ramas cortas compatibles, construye el segundo dibujo
y demuestra el cambio de órdenes y la conservación de los signos.

La [figura histórica](R3-cara.svg) señala el paso que faltaba en esta
etapa. La [compresión interactiva](R3-compresion.html) muestra una de
las herramientas que permitieron resolverlo.

## Qué puede usarse ya

| Resultado | Alcance |
| --- | --- |
| [`relative_schoenflies`](External/R3SchoenfliesProof.lean) | Todo homeomorfismo entre dos curvas de Jordan del plano del proyecto se extiende al plano. |
| [`free_aligned_unoriented`](External/R3SchoenfliesProof.lean) | Para cualquier carta y triple libre, una carta del mismo dibujo normaliza el polo, conserva los órdenes y permite las dos elecciones de triángulo modelo. |
| [`free_aligned`](External/R3SchoenfliesProof.lean) | Si el polo inicial está normalizado, se conservan además los signos y, por tanto, las 1.938 variables primarias. |
| [`Alignment.closed_face`](Continuous/R3Alignment.lean) | La imagen de la región triangular cerrada toca el dibujo exactamente en los tres lados. |
| [`Site.patch`](Continuous/R3Construction.lean) | Dada una carta que ya encaja el dibujo inicial, produce el segundo dibujo esférico, su carta y la relación de reemplazo. |
| [`minimum_or_model`](External/R3SchoenfliesProof.lean) | Hay un modelo del prefijo con los mismos signos o existe una obstrucción geométrica en un mínimo. No presupone el ajuste simultáneo. |

### Cómo se obtiene la región vacía

La [biblioteca de Álvaro Begué](https://github.com/alonamaloh/schoenflies-lean/tree/05a43d29cde026618777db3d4e4316204ccca237) trabaja en el plano euclídeo.
[El puente](External/R3Euclidean.lean) transporta el teorema a ℝ × ℝ con
la norma del máximo. La bola unidad en estas coordenadas es un cuadrado.

La demostración [parametriza la frontera](Continuous/R3Boundary.lean) por
el círculo aditivo. Al enviar el triángulo al borde del cuadrado, la
[conexión del resto del dibujo](Continuous/R3Residual.lean) obliga a que
todo el resto esté estrictamente dentro o estrictamente fuera. Si está
dentro, la cara vacía contiene el infinito de la carta inicial.

En ese caso se elige un punto interior libre de aristas. Un
[homeomorfismo](Continuous/R3Center.lean) lleva el centro del cuadrado a
ese punto y fija el borde y el exterior. El [cambio de punto del infinito](Continuous/R3Pole.lean)
combina traslación, inversión y reflexión. La reflexión compensa el cambio
de orientación de la inversión. La [comparación de los giros](Continuous/R3Rechart.lean)
de las tres ramas en cada contacto conserva el primer polo y los signos.
[La nueva carta](Continuous/R3Disk.lean) sigue leyendo las mismas aristas
en los mismos tiempos. Este argumento usa la extensión relativa directamente
y puede compilarse sin el puente anterior de TuriMath.

### Por qué hacen falta dos radios en esta construcción

Se toma un radio exterior R mayor que 1 que deja fuera todos los vértices
originales y las otras quince aristas. Para un radio menor r, con
1 < r < R, en cada arista se elige la primera y la última visita al
cuadrado cerrado de radio r. Los [seis cortes](Continuous/R3SixEnds.lean)
son distintos y ambos cruces de cada arista quedan estrictamente entre
sus cortes. Las ramas que siguen hacia los vértices originales son
disjuntas incluso en sus extremos de corte.

Un arco continuo puede salir del cuadrado pequeño entre esas dos visitas.
[La prueba de compacidad](Continuous/R3Nested.lean) permite escoger r de
modo que **el tramo entero** quede en el cuadrado abierto de radio R.
[`Neighborhood`](Continuous/R3Local.lean) reúne todas estas conclusiones.

### Correspondencia con la plantilla

La [identificación de las fronteras](Continuous/R3BoundaryMap.lean) se
construye pegando tres intervalos por los extremos. La igualdad de
parámetros sobre cada lado es parte de la conclusión. Para el modelo
con el lado horizontal arriba, los cruces A–B, A–C y B–C corresponden
respectivamente a (0,0), (1,1) y (−1,1). En el otro modelo son (0,0),
(−1,−1) y (1,−1). La [región abierta](Continuous/R3ModelFace.lean)
es |x| < y < 1 en el primer caso y |x| < −y < 1 en el segundo.

Para pasar de la frontera al interior, [`bounded_side`](Continuous/R3BoundedSide.lean)
usa una función continua que se anula exactamente sobre el borde. Un rayo
que empieza fuera del cuadrado alcanza valores positivos sin cruzar el
borde. Un punto de valor negativo y la conexión del interior determinan
el signo en la otra región. Así se comprueba que la carta extendida
lleva el interior indicado precisamente a la cara vacía.

## Prolongación de los tres lados

[`Extensions`](Continuous/R3Extensions.lean) pide elegir una extensión que
también lleve las dos continuaciones de cada lado hasta sus cortes, que
quepa en el radio exterior y que deje fuera las seis colas restantes.
[`Fit`](Continuous/R3TailMatch.lean) da una variante algo más flexible.
Solo pide igualdades de imágenes de los tres tramos y las dos condiciones
de separación. Permite otra parametrización de los lados. Basta una
elección admisible de cortes.

De ahí se deducen los [relojes y sus sentidos](Continuous/R3ArcMatch.lean).
Se pegan los nuevos caminos, se verifican los
[contactos](Continuous/R3SiteContacts.lean), la transversalidad
[interior](Continuous/R3SiteAxes.lean) y
[exterior](Continuous/R3ExteriorAxes.lean), y se construye el
[dibujo esférico](Continuous/R3Construction.lean). Se reutilizan los
datos combinatorios que la interfaz vincula al grafo y a los pares de
aristas. Las nuevas posiciones de cruce, su unicidad, la ausencia de
cruces triples y el efecto en las lecturas primarias se demuestran.

El [módulo final](External/R3Theorem.lean) construye directamente
`Extensions` para un entorno elegido tras el ajuste. Demuestra además
`Straightening`, `FitAtMinimum` y la implicación al prefijo de 484.753
cláusulas. La [prueba detallada](R3-Teorema.md) recoge la diferencia entre
conservar la identificación de los lados y fijar de antemano los seis cortes.

## Reproducción

Se necesitan Lean 4.36.0, Python 3, Bash, GNU patch y Mathlib en
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, con sus dependencias.
Se incluyen las 128 fuentes originales necesarias de Schönflies bajo
[Apache 2.0](vendor/schoenflies-lean/LICENSE) y un
[parche separado](tests/schoenflies-4.36.patch). El adaptador verifica
las huellas de las fuentes, del parche y del resultado. Las fuentes de
Mathlib y Schönflies permanecen intactas. No hace falta descargar otra
copia de Schönflies.

Desde la raíz del proyecto, con Mathlib instalado en el directorio hermano,
ejecutar los siguientes comandos. Si ya se compiló la capa continua de
esta versión, basta el último.

```sh
lake --no-ansi --wfail build
bash Continuous/check.sh ../mathlib4 --replay
bash tests/check_r3_schoenflies.sh ../mathlib4 --replay
```

El último comando usa un directorio nuevo bajo `.lake/r3-schoenflies`.
Si la instalación de Mathlib es parcial, compila allí las dependencias
adicionales de Schönflies. El archivo `lean-path.sh` que se indica al
final permite importar `R3SchoenfliesProof` y `R3Theorem`. Los comandos para repetir el
cotejo del DIMACS están en [R3.md](R3.md). Véase la
[auditoría de esta etapa](Auditoria-schonflies.txt).

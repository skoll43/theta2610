# Regularización de un thrackle en la esfera

**Lean demuestra que un dibujo continuo en la esfera concreta admite un
representante poligonal con los mismos encuentros y los mismos órdenes
cíclicos.** La aproximación puede hacerse con cualquier tolerancia positiva.
Si dos aristas se cruzan en los tiempos t y u, el dibujo nuevo conserva
esos tiempos y la posición del cruce, y las dos aristas son rectas y
transversales en un entorno de ese punto.

La justificación matemática estaba en el apartado 2.1 del checkpoint
`K_proof_checkpoint_v3_8.md`. Aquí se formaliza la existencia del
representante mediante una construcción directa. El resultado principal
es [`Concrete.regularize`](Continuous/D2ConcreteTheta.lean). Todos los
nombres de esta guía están dentro de `Db666.D2Geometry`.

## Qué se puede aplicar

| Datos de partida | Resultado |
| --- | --- |
| Un sistema finito de arcos continuos e inyectivos con parámetros marcados que incluyen todos los encuentros | [`ArcSystem.polygonal_turns`](Continuous/D2Approximation.lean) conserva las incidencias, las marcas y los giros de todas las ternas de ramas. |
| Un conjunto de marcas en las que dos pares de ramas alternan | [`ArcSystem.regularize`](Continuous/D2Flatten.lean) añade pasos afines en esas marcas. |
| Una identificación de la superficie con la esfera, caminos inyectivos que recorren las aristas y `ExactArcs` | [`sphere_polygonal`](Continuous/D2Regularization.lean) obtiene una carta plana común y representantes poligonales. Con alternancia, `PlaneFamily.regularize` obtiene además los bloques transversales. |
| Un `TopologicalS2Thrackle Concrete.model G` | [`Concrete.regularize`](Continuous/D2ConcreteTheta.lean) deriva los datos anteriores, incluida la alternancia, y obtiene un homeomorfismo entre las uniones de aristas. |
| Θ(2,6,10) en el modelo concreto, `rot1` y dos comparaciones de giro en los polos de la carta elegida | [`Concrete.theta`](Continuous/D2ConcreteTheta.lean) obtiene la asignación primaria del dibujo continuo, la satisfacción de las 15.288 cláusulas de orden y las [bandas con puertos](Puertos.md) del representante para todos los cortes. |

El siguiente fragmento se usa dentro de una prueba con un thrackle
concreto `T` y una hipótesis `hε : 0 < ε`.

```lean
obtain ⟨A, aproximar⟩ := Concrete.regularize T
obtain ⟨R, conserva, ⟨J, punto⟩, D, caminos, carta, ⟨C⟩⟩ := aproximar ε hε
```

La carta `A` permanece fija al cambiar ε. El campo `conserva.approx.close`
acota el desplazamiento de cada punto por ε en la norma máximo del plano.
`conserva.approx.same` compara dos aristas cualesquiera, incluso la misma
arista. Para todos los parámetros t y u se cumple

```lean
R.F e t = R.F d u ↔ A.path e t = A.path d u
```

`J` es el [homeomorfismo de las uniones de aristas](Continuous/D2GraphHomeo.lean).
`punto` identifica su acción en cada arista con la conservación del
parámetro. `D` es la realización poligonal y `C` contiene un segmento
alrededor de cada incidencia de cruce con determinante no nulo frente a
la otra arista. La prueba de existencia usa elección clásica.

## Dónde interviene la topología

La interfaz original `S2JordanSchoenfliesModel` permite que el tipo de
puntos sea finito. El testigo combinatorio del pentagrama tiene 22
puntos. Se [demostró en Lean](Continuous/D2FiniteCounterexample.lean)
que ninguna topología sobre ese tipo permite identificarlo con la
esfera ni parametrizar sus aristas inyectivamente por [0,1]. La
obstrucción es del testigo elegido. El pentagrama geométrico habitual
sí tiene una realización continua.

En [`Concrete.model`](Continuous/D2ConcreteSphere.lean) la esfera es la
compactificación por un punto de ℝ × ℝ. Cada arista incluye un camino
continuo e inyectivo. Su interior es la imagen de (0,1). Un cruce interior
incluye una carta de la esfera en la que, dentro de un cuadrado abierto,
las dos imágenes son exactamente los dos ejes. Se permite invertir la
orientación y cambiar las velocidades. Las curvas de Jordan del modelo
vienen con una carta que las lleva al borde del cuadrado unidad.
`crossOdd` se define por desigualdad de lados de los extremos. Deducir
cartas para toda curva de Jordan y justificar la paridad por un conteo
de intersecciones son problemas independientes de esta construcción.

## Por qué se conserva el orden

1. **Se elige un punto fuera de todas las aristas.** Una arista inyectiva
   tiene interior vacío. Si cubriera un disco, la inversa asignaría
   tiempos a una circunferencia pequeña. El teorema del valor intermedio
   daría dos puntos opuestos con el mismo tiempo. La [carta común](Continuous/D2SphereChart.lean)
   lleva al infinito un punto del complemento.
2. **Se controla el giro de tres ramas.** Desde cada marca se recorre la
   mitad de cada tramo incidente. El [giro del trípode](Continuous/D2TripodTurn.lean)
   se obtiene levantando un producto de secantes complejas. El giro
   depende solo de las [ramas iniciales](Continuous/D2RetimedTurn.lean).
   La [estabilidad uniforme](Continuous/D2TurnStable.lean) y la finitud
   de las ternas dan una tolerancia que sirve para todas a la vez.
3. **Se reemplazan los arcos.** Una [subdivisión fina](Continuous/D2FineMesh.lean)
   acota el tamaño de los tramos. En bolas disjuntas alrededor de sus
   extremos se usan la última salida y la primera entrada. Esto permite
   que una curva visite varias veces la misma bola. Se sustituyen las
   puntas por [segmentos radiales](Continuous/D2Rays.lean). Cada parte
   central se une en un abierto separado mediante un [arco poligonal
   simple](Continuous/D2OpenArc.lean). El [recorte](Continuous/D2Splice.lean)
   y el [pegado](Continuous/D2GapPolygon.lean) excluyen los encuentros
   adicionales.
4. **Se deduce la alternancia.** En la carta local se deforman los cuatro
   semiejes hacia los siguientes. La [deformación](Continuous/D2RotatedAxes.lean)
   conserva el giro. Invertir una terna cambia su signo y el giro nunca
   es cero. La [comparación de ramas](Continuous/D2ArmPair.lean) y la
   [elección del orden](Continuous/D2FanTurns.lean) dan una de las dos
   orientaciones alternadas en la carta global.
5. **Se enderezan los cruces.** Se interpolan los ángulos conservando
   [cuatro direcciones distintas](Continuous/D2FanSpin.lean) y se igualan
   las velocidades cerca del centro. El [cambio local](Continuous/D2StraightFan.lean)
   deja fijo el exterior de una bola que evita las demás marcas. Una
   segunda aproximación conserva los tramos ya afines. Dos segmentos
   paralelos que compartieran un punto interior tendrían otro punto
   común, en contradicción con la unicidad del cruce. Así se obtienen los
   [bloques transversales](Continuous/D2GermBlocks.lean).

## Qué se transfiere a Θ(2,6,10)

El signo de un cruce se lee en la terna formada por las dos ramas
crecientes y la decreciente de la primera arista.
[`PlaneFamily.sign_of_crossing`](Continuous/D2TurnSignBridge.lean)
demuestra que un giro positivo en esa terna equivale al bit falso en la
convención del determinante. Los órdenes se leen comparando los tiempos.
[`continuousPrimary_eq`](Continuous/D2ContinuousPrimary.lean) demuestra la
igualdad de los 132 signos y los 1.806 órdenes con la asignación usada
en las bandas. La misma asignación sirve para toda tolerancia positiva.

En los dos polos se comparan las ternas de aristas (0,2,8) y (1,17,7)
con la reflexión fijada por la permutación de dardos.
[`TurnPoles`](Continuous/D2SystemPoles.lean) exige esas dos comparaciones
sobre las curvas continuas. Los datos abstractos de la permutación por
sí solos no vinculan su orientación con la de una carta particular.

**Alcance.** Se demuestra un homeomorfismo del grafo dibujado. No se ha
extendido a toda la esfera. Las bandas y sus discos se construyen sobre el
representante. Para las variables primarias la igualdad se demuestra
directamente. El núcleo original se conserva. Sigue pendiente enlazar
su enunciado final con la entrada geométrica, completar las lecturas de
K y D2 y demostrar la exclusión de Θ. [D2-02](Cuerdas.md) utiliza la
regularización para obtener los extremos y el sentido de las cuerdas.

## Verificación

La [prueba con una parábola](tests/CheckD2Regularization.lean) empieza por
demostrar que el arco curvo carece de una cubierta poligonal finita.
Para cualquier ε positivo obtiene una aproximación que conserva los
extremos, el cruce con la recta vertical en t = u = 1/2 y todos los
giros. El ejemplo está definido en [`D2Parabola`](Continuous/D2Parabola.lean).

Con Lean 4.36.0 y [Mathlib v4.36.0 preparado](D2-01.md#reproducción),
desde la raíz del proyecto se puede repetir la comprobación.

```sh
lake --no-ansi --wfail build
bash Continuous/check.sh ../mathlib4 --replay
```

El [registro de esta etapa](Auditoria-regularizacion.txt) incluye las
huellas de los 181 módulos, las cinco pruebas de ejemplo y las 397
consultas de axiomas de aquella versión de la capa continua. La
[auditoría de D2-04](Auditoria-arco1.txt) incorpora la versión actual.
El paquete contiene fuentes y
datos de prueba. Mathlib y los objetos compilados se mantienen aparte.

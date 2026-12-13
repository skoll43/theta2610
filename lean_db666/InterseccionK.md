# K2 · Intersección orientada y prefijo de Θ(2,6,10)

**Actualización.** La [etapa de la esfera](Esfera.md) elimina las hipótesis
explícitas de carta, giro de los polos y rotación de este resultado en el
modelo concreto. Este documento describe la etapa anterior de K2.

**Resultado.** Si existe un dibujo de la clase `rot1` con las condiciones
geométricas que se detallan abajo, sus 1.938 valores de signo y orden se
extienden a una sola asignación que satisface las 324.141 cláusulas de orden,
K y D2 generadas por Lean. [`Concrete.theta_archived_prefix`](Continuous/KEncoding.lean)
es el teorema para la orientación archivada. Una [prueba ejecutable](tests/CheckKPrefix.lean)
coteja la fórmula de ese mismo teorema con las primeras 324.141 filas del
DIMACS de referencia.

## Qué dice K2

Al cortar una arista, cada vértice exterior z tiene varias piernas que lo
unen con la frontera. Dos de ellas forman una cuerda C que va de P₁ a P₂
pasando por z. En otro vértice w se elige una cuerda B de Q₁ a Q₂.
Escribamos χ(Q) = 1 si Q está en el arco abierto positivo de P₁ a P₂ sobre
la frontera, y χ(Q) = 0 en caso contrario.

Sea σ(p) el signo del cruce p orientado según los recorridos de C y B.
[`KChord.signed_identity`](Continuous/KIdentity.lean) demuestra en los enteros

$$
\sum_{p\in C\cap B}\sigma(p)=\chi(Q_1)-\chi(Q_2).
$$

Por ejemplo, si se encuentran tres veces y los signos en el recorrido de B
son +1, −1 y +1, la suma vale +1. Q₁ está en el arco y Q₂ queda fuera.
Con cuatro cruces, las contribuciones se cancelan y los dos indicadores
coinciden. En todos los casos el valor absoluto de la suma es a lo sumo uno.

## Cómo se demuestra en Lean

1. **Localizar los cruces.** Hay cuatro pares posibles de piernas. La
   [biyección](Continuous/KEvents.lean) obtenida en la etapa de [K1](CorteK.md)
   identifica los activos con los puntos comunes. Al ordenar los
   [tiempos de visita](Continuous/KTimes.lean) sobre B, cada cruce aparece
   una vez. Las [direcciones](Continuous/KDirections.lean) de las dos piernas
   corrigen el signo de las aristas almacenadas. Se invierte el signo
   exactamente cuando una sola de las dos direcciones se invierte.
2. **Comparar cruces consecutivos.** Sean p y q consecutivos sobre B.
   Entre ellos hay tres caminos. Uno sigue C, otro sigue B y el tercero
   recorre las partes restantes de C y une sus puertos por el interior
   de la banda retirada. [La construcción](Continuous/KLoop.lean) prueba
   que dos caminos distintos solo se encuentran en los extremos.
   [`ThetaPaths.opposite`](Continuous/KThetaTurn.lean) demuestra que los
   giros de las tres ramas en los dos extremos son opuestos. De ahí
   [`KChord.consecutive`](Continuous/KSwitch.lean) obtiene la alternancia
   de los signos aunque p y q aparezcan en orden inverso sobre C.
3. **Leer los extremos.** El tramo de B anterior al primer cruce y el
   posterior al último permiten [comparar tres ramas](Continuous/KEnds.lean)
   con el orden de la frontera. Así se obtienen los dos indicadores.
   [El caso sin cruces](Continuous/KZero.lean) da la igualdad de ambos.
4. **Sumar.** [`KChord.traversal`](Continuous/KIdentity.lean) construye el
   recorrido cronológico. Cada signo es el indicador anterior menos el
   siguiente. Al sumar se cancelan los indicadores interiores. Una
   permutación devuelve los términos al orden que usa el codificador.
   La prueba jamás exige que el orden de sus cuatro casillas sea el de
   los cruces sobre B.
5. **Extender la asignación.** [`integer_terms`](Continuous/KIdentity.lean)
   expresa la misma suma con los literales de activación.
   [`step_extends`](Continuous/KBalance.lean) usa los dos indicadores de arco,
   las puertas AND y la suma agrupada en una sola extensión. La
   [inducción sobre los pares y los cortes](Continuous/KRun.lean) conserva
   las cláusulas satisfechas y las comparaciones ya calculadas.
   [`theta_order_k_d2`](Continuous/KEncoding.lean) usa el siguiente
   identificador libre de K para iniciar D2 en la misma regularización.

## Alcance del teorema

La entrada es un `TopologicalS2Thrackle` de Θ(2,6,10) en `Concrete.model`,
con una [`PlaneFamily`](Continuous/D2ContinuousMesh.lean) que representa sus
arcos parametrizados en una carta común. Se requiere la clase `rot1` y
[`TurnPoles`](Continuous/D2SystemPoles.lean), la concordancia de los giros
de las tres ramas en cada polo con el bit de reflexión extraído.
La versión general admite ambas orientaciones y una lista de cortes de
D2 cuerda–cuerda. Para especializar al archivo se usa el bit `false` y la
[lista de 21 cortes](Continuous/D2PairFamily.lean).

La prueba construye las bandas, los cruces orientados y su recorrido a
partir de estos datos. El generador recibe el grafo, la orientación y los
cortes. La traza del codificador de Python solo interviene en las pruebas
de comparación. Suponer un dibujo para construir la asignación deja
abierta la existencia de ese dibujo.

## Qué se cotejó

Lean [cuenta sin duplicados](Continuous/KJobCounts.lean) 133 pares por
cada uno de los seis cortes incidentes en un polo, y 165 por cada uno de
los otros doce. En total son 2.778 pares de cuerdas. En las dos orientaciones,
por separado, se obtuvieron los siguientes recuentos.

| Términos posibles en un par | Pares | Términos |
| ---: | ---: | ---: |
| 1 | 348 | 348 |
| 2 | 84 | 168 |
| 3 | 376 | 1.128 |
| 4 | 1.970 | 7.880 |
| **Total** | **2.778** | **9.524** |

Un término posible se activa solo si el cruce pertenece a ambas piernas.
Los números de la tabla describen la fórmula. No cuentan cruces realizados
por un dibujo. Hay 7.368 términos que conservan el signo de referencia
y 2.156 que lo invierten.

| Familia | Cláusulas |
| --- | ---: |
| Orden | 15.288 |
| K1 con sus comparadores | 579 |
| K2, comparaciones y arcos | 82.306 |
| K2, 8.036 puertas AND | 24.108 |
| K2, sumas con 22.708 indicadores | 127.174 |
| D2, 21 cortes | 74.686 |
| **Prefijo** | **324.141** |

El [cotejo de K](tests/CheckKPairs.lean) verificó las 234.167 cláusulas
de K en cada orientación y rechazó 24 alteraciones de la traza.
La orientación reflejada se compara con una ejecución separada del
codificador. El archivo de referencia corresponde a la orientación sin
reflejar.

El [cotejo directo](tests/CheckKPrefix.lean) calcula `archivedPrefix` y
compara cada cláusula con la línea correspondiente del original, sin
renumerar, saltar filas ni leer una traza. El DIMACS extraído cambia la
cabecera a `p cnf 63592 324141`. Las cláusulas coinciden byte por byte.
Se usan todos los identificadores del 1 al 63.592 y el siguiente es 63.593.

| Archivo descomprimido | SHA-256 |
| --- | --- |
| Original | `c7a4b13c5db1b4603159ba07ca1bfb73d7e32ee5a1188022a2b93c39e37512f2` |
| Prefijo | `ee1011723d91ba656478b22454b952df0af88ddff94dad4878b3079fa2c35f8d` |

## Reproducción

El [README](README.md#reproducción) contiene los comandos completos.
Con el núcleo y Mathlib ya preparados, basta ejecutar desde la raíz del
proyecto los siguientes comandos para las pruebas nuevas.

```sh
python3 -B tests/check_k_d2_trace.py tests/theta2610 --trace .lake/operations.txt --cnf .lake/original.cnf
python3 -B tests/check_k_pairs.py tests/theta2610 .lake/k-pairs.txt
K_PAIRS=.lake/k-pairs.txt K_PREFIX=.lake/original.cnf bash Continuous/check.sh ../mathlib4 --replay
sha256sum .lake/d2/prefix.cnf
```

La [auditoría](Auditoria-interseccionK.txt) registra 312 módulos y
1.240 consultas de axiomas de la capa continua. Los [ejemplos de signos](tests/CheckKSigns.lean)
incluyen cero a cuatro cruces y un orden de casillas que fallaría como
recorrido cronológico.

**Límite de la verificación.** La igualdad con el archivo se verificó al
ejecutar los programas. Falta certificar la conexión con la base de cláusulas
del verificador en Lean, obtener las hipótesis geométricas desde la entrada
del teorema global y tratar las 160.640 cláusulas posteriores de K13, R-III
y simetría, los 119.449 cortes T externos y el enlace con las refutaciones
por hoja. El [estado global](README.md#obligaciones-pendientes) distingue
esas obligaciones del resultado de K2.

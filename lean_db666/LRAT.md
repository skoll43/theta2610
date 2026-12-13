# Θ(2,6,10) · Pruebas LRAT y reducción a 173 hojas

> Informe de una etapa anterior. La [prueba de la hoja 23](Hoja-23.md) deja 171 hojas pendientes.

[Teoremas finales de la etapa](External/LTheorem.lean) · [Firmas históricas](tests/audit-lrat/enunciados.txt) · [Auditoría](Auditoria-lrat.txt) · [Lista pendiente](tests/audit-lrat/pendientes.csv)

**La [reducción posterior](Reduccion.md) ya descarta 120 hojas a partir
del dibujo.** Este informe documenta la etapa que construyó las 39
refutaciones RUP tras descartar 81 hojas directamente. La comprobación por
ejecución de `LBatch.inputsOK` que se usó en esa etapa se conserva como
control de la numeración. Las [firmas actuales](tests/audit-reduccion/enunciados.txt)
ya prescinden de esa hipótesis. La inexistencia global sigue abierta.

## Qué está demostrado

| Grupo | Hojas | Justificación |
| --- | ---: | --- |
| [K](Continuous/LStar.lean) | 26 | Dos cláusulas de la estrella de la arista 1 fuerzan la implicación del signo 15 al 20. |
| [D2](Continuous/LDTwo.lean) | 55 | Seis pares de aristas imponen nueve cláusulas sobre signos. |
| [Pruebas unitarias reutilizadas](Continuous/LPair.lean) | 2 | Hojas 17 y 227 del lote anterior. |
| [Nuevas pruebas de dos pasos](Continuous/LShort.lean) | 6 | Hojas 230, 216, 225, 74, 75 y 65. |
| [Otras pruebas nuevas](tests/rot1-lrat) | 31 | Entre ellas la [hoja 18](Continuous/L18.lean) y la [hoja 79](Continuous/L79.lean). |
| **Pendientes** | **173** | Cubos que siguen en `LBatch.pending`. |

El lote anterior cubría 83 hojas. En esta etapa 81 de ellas se justifican
directamente, y se conservan las dos restantes. Las 37 nuevas se eligieron
por el tamaño histórico de sus certificados. El recuento es 81 + 2 + 37 = 120.
Cada caso se identifica por su índice **y su lista ordenada de literales**.

### De la geometría a 212 hojas sin consultar archivos

Para K se mantiene simbólico el primer índice auxiliar. Si se llama `z` a
ese auxiliar, las dos cláusulas obtenidas son `¬15 ∨ 20 ∨ ¬z` y `z`. Por
eso ningún modelo de la base puede tener simultáneamente 15 verdadero
y 20 falso. El kernel cuenta 26 cubos que fijan esos dos valores.

Para D2, `pair_selected` aísla una llamada del generador y demuestra que
sus índices auxiliares se pueden tratar simbólicamente. Se eliminan los
auxiliares locales de seis llamadas para obtener las nueve cláusulas de
`dTwoClauses`. El kernel identifica 55 cubos que las contradicen. Verifica
también que ninguno de esos 55 está entre los 26 anteriores.

[`Concrete.theta_live_tree`](External/LTheorem.lean) parte únicamente del
supuesto dibujo. Obtiene una hoja de `liveTree` y una asignación que
satisface sus unidades y el [modelo geométrico](Triangulos.md). El tamaño
212 se demuestra en [`direct_count`](Continuous/LDirect.lean).

### De 212 a 173 mediante certificados locales

Para las tres primeras hojas se deduce una unidad por contradicción al
suponer su opuesto. Luego se deriva la cláusula vacía con esa unidad.

| Hoja | Unidad deducida | Pasos RUP | Referencias | Bytes LRAT |
| ---: | ---: | ---: | ---: | ---: |
| 230 | −1748 | 2 | 112 | 759 |
| 216 | −1748 | 2 | 112 | 759 |
| 225 | −177 | 2 | 113 | 766 |

[El comprobador](Continuous/LRup.lean) usa un árbol binario para consultar
las cláusulas y un bit por literal para rastrear la propagación. Una pista
debe dejar una sola unidad o producir un conflicto. Cada cláusula añadida
queda justificada al obtener una contradicción bajo su negación. El
comprobador termina con una cláusula vacía. `LRup.check_sound` demuestra
que una prueba aceptada contradice cualquier asignación que satisfaga la
tabla inicial.

[La entrada local](Continuous/LInput.lean) enumera las cláusulas necesarias
en orden de índice original y añade las unidades del cubo en el orden del
árbol. Los certificados grandes [codifican los datos como enteros](Continuous/LPack.lean).
Los lemas `validN` usan `decide +kernel` sobre los valores decodificados.
Las 39 verificaciones se reúnen en `LBatch.checked`. La prueba de
`LBatch.partition` comprueba la pertenencia, los índices sin repeticiones,
el recuento y la igualdad con la lista obtenida al descontar estos casos de
las [210 hojas anteriores](tests/audit-triangulos/pendientes.csv).

### Solo seis cortes T

Las 39 refutaciones usan 14.907 posiciones distintas, de las que 14.901
son de la base. Los seis testigos restantes están en
[LSix](Continuous/LSix.lean). El kernel demuestra `six_valid` con
`verifyAllTCuts` sobre los grafos generados a partir de Θ(2,6,10).

| Posición desde uno | Línea del lote T | Triángulo | Hoja |
| ---: | ---: | ---: | ---: |
| 490.451 | 5.670 | 65 | 83 |
| 504.692 | 19.911 | 102 | 111 |
| 516.302 | 31.521 | 275 | 55 |
| 519.908 | 35.127 | 145 | 108 |
| 539.039 | 54.258 | 43 | 111 |
| 552.292 | 67.511 | 51 | 248 |

[`sparse_sat`](Continuous/LSparse.lean) justifica insertar los seis cortes
en sus posiciones originales de una base que deja vacías las demás posiciones
del bloque T. Se puede comprobar esta etapa sin verificar el lote entero.
El criterio `inputsOK` comprueba que cada cláusula de las tablas se encuentra
exactamente en su posición en esa base.

## Qué falta para la inexistencia

Falta resolver las [173 hojas restantes](tests/audit-lrat/pendientes.csv).
[`ThetaT.LBatch.of_batches`](External/LTheorem.lean) permite usar para
cada hoja su propio lote de cortes T verificados y la refutación para
esa base. `of_pending_files` admite un lote común y las parejas de
archivos CNF y LRAT. La [comprobación de índices](tests/CheckLIndex.lean)
sigue disponible como cotejo ejecutable.

La afirmación se refiere a la esfera concreta y a modelos con una
realización geométrica. El alcance de la [interfaz abstracta](Esfera.md)
se mantiene. El manifiesto histórico atribuye a las 173 trazas restantes
268.469.249 pasos y 16.919.431.105 bytes. El porcentaje de hojas tratadas
no estima el porcentaje de tiempo de cálculo ahorrado.

## Reproducción

Lean 4.36.0, [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
compilada en la revisión enlazada, Bash, Python 3.10 o posterior, gzip y
GNU patch. Las fuentes de [Schönflies](R3-Schonflies.md) están incluidas.
El verificador se ejecuta sobre las pruebas incluidas, sin un solucionador
SAT externo. Desde la raíz de `lean_db666` ejecutar

```sh
sha256sum --check --quiet tests/audit-26/fuentes.sha256
lake --no-ansi --wfail build
python3 -B tests/check_k_d2_trace.py tests/theta2610 --cnf .lake/original.cnf
SYM_PREFIX=.lake/original.cnf bash Continuous/check.sh ../mathlib4 --replay
bash tests/check_r3_schoenflies.sh ../mathlib4 --replay
```

El script continuo ejecuta las verificaciones de una en una para limitar
el consumo de memoria. Para repetir únicamente el cotejo de las 39 pruebas,
usar la línea `source` que imprime el último script y ejecutar

```sh
bash tests/check_lrat_batch.sh .lake/d2/rot1-with-cuts.cnf
```

[El script](tests/check_lrat_batch.py) verifica el manifiesto, cada fórmula
de hoja y su SHA-256, reconstruye los términos Lean y ejecuta
`lrat_check_fast` sobre las fórmulas completas. También se compara
la extracción de los [seis testigos](tests/rot1_six.py). Los certificados
nuevos tienen sus propias huellas, que figuran en [el registro](tests/audit-lrat/cli.txt).

### Regenerar candidatos

Los 37 certificados suman 1.913.487 bytes con 16.115 adiciones RUP.
Se generaron candidatos con CaDiCaL 2.1.2 y se conservaron solo los
antecedentes de la contradicción. Para seis hojas se eligieron pruebas
más cortas halladas por propagación en las dos ramas de una variable.
Para generar otros candidatos en un directorio independiente se puede usar

```sh
python3 -B tests/rot1_lrat.py .lake/d2/rot1-with-cuts.cnf .lake/candidatos 230 216 225
```

El comando necesita `cadical` en la ruta o la opción `--solver`.
El solucionador y la reducción de dependencias aportan candidatos que
deben pasar el verificador. Los [datos originales de esta etapa](tests/rot1-lrat)
permiten reproducir la demostración sin repetir la búsqueda.

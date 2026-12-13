# Θ(2,6,10) en la esfera · Reducción a 173 hojas

> Informe de una etapa anterior. La [prueba de la hoja 23](Hoja-23.md) deja 171 hojas pendientes.

[Teorema](External/LTheorem.lean) · [Firmas verificadas](tests/audit-reduccion/enunciados.txt) · [Auditoría](Auditoria-reduccion.txt) · [Hojas pendientes](tests/audit-lrat/pendientes.csv)

**Lean demuestra que cualquier thrackle de Θ(2,6,10) en la esfera concreta daría un modelo de una de las 173 hojas pendientes.** El teorema solo pide el supuesto dibujo. Se han descartado 120 de las 293 hojas originales. La inexistencia global sigue abierta.

```lean
theorem Concrete.theta_reduced (U : TopologicalS2Thrackle Concrete.model theta2610SimpleGraph) :
    ∃ p ∈ ThetaT.LBatch.pending, ∃ a : Assign, ThetaT.Model a ∧ cubeSat a p.2 = true
```

Las 120 exclusiones se reparten entre 26 por la estrella de K, 55 por seis pares D2 y 39 por pruebas locales RUP. La [partición](Continuous/LBatch.lean) identifica cada hoja por su número y su cubo ordenado. Esta etapa justifica las 39 pruebas en el modelo geométrico. El recuento de pendientes coincide con el de [la etapa anterior](LRAT.md), donde la aplicación al dibujo aún dependía de `inputsOK`.

## Cómo se elimina la hipótesis

Una carta orientada y elegida por simetría produce dos asignaciones. La primera satisface la fórmula completa y los cortes T verificados. La segunda satisface conjuntamente las cláusulas usadas en las 39 refutaciones. Ambas coinciden en las 1.938 variables primarias. El [lema de transferencia](Continuous/LTransfer.lean) comprueba que todas las unidades de los 39 cubos usan esas variables. Si el primer modelo cae en uno de ellos, el segundo satisface la tabla local y las mismas unidades. Eso contradice su certificado. La conclusión conserva el modelo completo de la primera asignación.

[Las referencias](Continuous/LRefs.lean) acreditan que cada tabla local es una sublista de la lista común de pares formados por número y cláusula. [Los recuentos](Continuous/LCounts.lean) prueban que hay 47.952 referencias y 14.907 números distintos, en orden estrictamente creciente.

| Familia | Filas distintas | Evidencia utilizada |
| --- | ---: | --- |
| Orden | 565 | [Cláusulas de transitividad](Continuous/LOPos.lean) en sus posiciones originales. |
| K | 7.785 | [Los 18 cortes](Continuous/LKPos.lean) y el cursor de variable 49.771. |
| D2 | 4.951 | [Los 21 cortes](Continuous/LDPos.lean) y el cursor de variable 63.593. |
| K₁,₃ | 1.584 | [Asignación común para ambos polos](Continuous/LClaw.lean), obtenida de las leyes de cuerdas y patas. |
| R-III | 0 | La normalización geométrica sigue formando parte de la elección de la carta. |
| Simetría | 16 | [Proyección de los signos elegidos](Continuous/LProjection.lean) con primera variable local 103.131. |
| T | 6 | [Seis testigos verificados](Continuous/LSix.lean) y la paridad triangular de la carta. |
| **Total** | **14.907** | [Composición de las pruebas](Continuous/LBridge.lean). |

Para orden, K y D2 se demuestra la posición exacta de 13.301 filas dentro del prefijo generado de 324.141 cláusulas. Los intervalos de [Span](Continuous/LSpan.lean) son abiertos a la izquierda y cerrados a la derecha. Se componen conservando la numeración global, que comienza en uno. La [caché de K](Continuous/LKPosCache.lean), la [ordenación de sumas](Continuous/LKPosKernel.lean) y la [consulta de primarias](Continuous/LClawId.lean) tienen pruebas de equivalencia con sus definiciones originales.

En K₁,₃, [la construcción geométrica](Continuous/LGeometry.lean) conserva una misma elección de lados para ambos polos. Las puertas y ecuaciones utilizadas se agrupan en 1.212 comprobaciones. Para cada ecuación se prueba [su pertenencia al programa](Continuous/LClawOps.lean). [El verificador](Continuous/LClawCheck.lean) comprueba los operandos, las cláusulas y su interpretación con esa elección de lados. La extensión conserva todas las variables anteriores a 63.593. El bloque de simetría conserva todos los valores anteriores a 103.131. Esto garantiza que las pruebas de las distintas familias se pueden usar a la vez.

### Alcance de la igualdad histórica

`inputsOK = true` exige además comprobar la posición de cada fila en un arreglo específico. Sigue verificada por ejecución. [`inputsOK_of_claw_layout`](Continuous/LBridge.lean) reduce la prueba de esa igualdad en el kernel a dos datos de K₁,₃, las posiciones de las 1.584 filas y el cursor final 83.783. El cotejo ejecutable de las 121.408 cláusulas de K₁,₃ es exacto. Esas dos obligaciones de numeración histórica **no son hipótesis de la reducción ni del teorema de inexistencia por lotes**.

## Lo que falta

[`of_batches`](External/LTheorem.lean) permite utilizar un conjunto diferente de cortes T verificados para cada una de las 173 hojas. Para un lote común, `of_pending_files` acepta la verificación de T y los archivos CNF y LRAT de las hojas pendientes. [La prueba de regresión](tests/CheckLReduction.lean) exige estas firmas sin la antigua condición de entrada.

Para medir qué información adicional hará falta, se buscó un modelo de las 14.907 cláusulas seleccionadas junto con las unidades de cada hoja pendiente. Las 173 búsquedas dieron un modelo. [El comprobador en Python](tests/rot1_models.py) verifica todos los literales necesarios usando los [testigos comprimidos](tests/audit-reduccion/modelos.txt.gz). Cada línea guarda el identificador de la hoja y un entero hexadecimal. El bit de menor peso corresponde a la variable menor de la lista ordenada de las 6.437 variables de esta prueba parcial.

Por tanto, descartar cualquiera de esas hojas requiere información adicional. La satisfacibilidad de esta subfórmula deja abierta la situación de la fórmula completa y la existencia de un dibujo. Para otros modelos esféricos sigue siendo necesaria la realización geométrica indicada en [Esfera.md](Esfera.md).

## Reproducción

Con Lean 4.36.0, la revisión de Mathlib indicada en [LRAT.md](LRAT.md) ya compilada y las herramientas de ese informe, ejecutar desde la raíz del proyecto.

```sh
sha256sum --check --quiet tests/audit-26/fuentes.sha256
lake --no-ansi --wfail build
python3 -B tests/check_k_d2_trace.py tests/theta2610 --cnf .lake/original.cnf
SYM_PREFIX=.lake/original.cnf bash Continuous/check.sh ../mathlib4 --replay
bash tests/check_r3_schoenflies.sh ../mathlib4 --replay
```

Con los módulos compilados, la fórmula combinada disponible y la línea `source` que imprime el último script ya ejecutada, el siguiente comando regenera los 48 archivos derivados en un directorio temporal y verifica los 173 modelos. Usa el [exportador](tests/ExportClaw.lean) para cotejar las cláusulas de ambos polos con el archivo rot1.

```sh
bash tests/check_rot1_rows.sh .lake/d2/rot1-with-cuts.cnf
```

Las pruebas de reducción son términos cerrados que Lean comprueba al compilar. La búsqueda SAT y los generadores de tablas quedan fuera de la cadena lógica.

# Θ(2,6,10) en la esfera · Exclusión de la hoja 23

[Teorema](External/WTheorem.lean) · [Firmas comprobadas](tests/audit-23/enunciados.txt) · [Auditoría](Auditoria-23.txt) · [171 hojas pendientes](tests/audit-23/pendientes.csv)

**Cualquier thrackle de Θ(2,6,10) en la esfera concreta tendría que satisfacer una de las 171 hojas pendientes.** El kernel de Lean comprueba la exclusión de la hoja 23. El recuento acumulado es de 122 hojas descartadas de 293, con 26 por K, 55 por D2 y 41 por refutaciones locales. La inexistencia global sigue abierta.

```lean
theorem Concrete.theta_after_23 (U : TopologicalS2Thrackle Concrete.model theta2610SimpleGraph) :
    ∃ p ∈ ThetaT.LBatch.W.remaining, ∃ a : Assign, ThetaT.Model a ∧ cubeSat a p.2 = true
```

El único argumento es el supuesto dibujo. Se conserva el modelo de la fórmula completa y los cortes T verificados. Para otros modelos de esfera sigue haciendo falta la realización geométrica descrita en [Esfera.md](Esfera.md).

La [etapa siguiente](Bloques-64.md) reúne esas mismas asignaciones en 64 bloques y demuestra la minimalidad de esta cobertura.

## La hoja y sus premisas

[La partición](Continuous/WFrontier.lean) comprueba el índice 23 y las siete unidades del cubo en el árbol original. Prueba la pertenencia a las 172 hojas de la [etapa anterior](Hoja-277.md), la ausencia de índices repetidos y la igualdad con la lista de 173 hojas de [la primera reducción geométrica](Reduccion.md) después de retirar 277 y 23.

```text
19  -87  -1917  5  14  -15  20
```

La [igualdad exacta](Continuous/WModel.lean) identifica la tabla del certificado con la concatenación de las seis familias siguientes. Cada fila conserva su índice, el orden de los literales, las repeticiones y las polaridades.

| Familia | Filas | Justificación |
| --- | ---: | --- |
| Orden | 947 | [Posiciones de las cláusulas de transitividad](Continuous/WO.lean) |
| K | 4.756 | [18 cortes](Continuous/WK.lean) dentro del prefijo original |
| D2 | 7.012 | [21 cortes](Continuous/WD.lean) y sus posiciones |
| K₁,₃ | 1.432 | [Una extensión para ambos polos](Continuous/WClaw.lean), con 1.197 grupos |
| Simetría | 21 | [Posición de cada fila](Continuous/WModel.lean) en el bloque original de 28 |
| T | 34 | [Testigos de paridad](Continuous/WTri.lean) en los grafos verificados |
| **Total** | **14.202** | `W.exact_sources` y `W.counts` |

El certificado no cita filas del bloque R-III. La normalización geométrica sí interviene al elegir la carta. [El lema de composición](Continuous/WSource.lean) construye una sola asignación que satisface las seis familias y conserva los valores de las 1.938 variables primarias de la carta. Las siete unidades son primarias. Si el modelo completo satisficiera el cubo, la asignación local también lo haría y se llegaría a una contradicción. [El paso geométrico](Continuous/WAfter.lean) utiliza esa contradicción para refinar la conclusión anterior sin pedir `inputsOK` ni suponer nada sobre un archivo.

## De la prueba LRAT al kernel

El [certificado](tests/piloto-23/leaf_23.lrat) ocupa 1.071.134 bytes. La ruta conserva el nombre del piloto de la etapa previa. Contiene 5.596 adiciones por propagación unitaria inversa (RUP), 33.091 literales derivados y 121.851 pistas. La CNF de la hoja tiene 103.139 variables y 604.237 cláusulas, incluidas las siete unidades.

1. [El origen](Continuous/WOrigin.lean) comprueba que la base local contiene exactamente las cláusulas de la tabla seguidas de las unidades del cubo.
2. [El historial](Continuous/WHistory.lean) anticipa las filas que publicará cada bloque. Cada entero empaquetado representa el identificador y los literales de una cláusula. Los bloques se pueden compilar de forma independiente.
3. [El lema de extensión](Continuous/WHolds.lean) exige tres comprobaciones por bloque. Sus entradas son una sublista del historial previo, sus pasos satisfacen el verificador RUP y las cláusulas que publica son exactamente las que ha derivado. [Las pruebas de control](tests/CheckWHolds.lean) cubren cambios de signo e identificador, filas repetidas e inferencias incompletas.
4. [La prueba local](Continuous/WProof.lean) encadena los 28 bloques desde la base inicial. El último acredita la cláusula vacía. Ninguna conclusión anticipada del historial se toma como hipótesis del resultado.

Los generadores de Python y el solver se usan para encontrar y representar la prueba. La validez de las inferencias se comprueba en el kernel mediante `decide +kernel`. La [comparación con el archivo](tests/audit-23/local.txt) y la [regeneración de las 79 fuentes](tests/audit-23/generacion.txt) son cotejos ejecutables adicionales.

## Qué queda por demostrar

Las 41 refutaciones locales citan 31.146 cláusulas distintas de la fórmula combinada. La hoja 23 comparte 3.978 con las 40 anteriores y añade 10.224. Para cada hoja restante, [el comprobador independiente](tests/w_models.py) valida un [modelo parcial](tests/audit-23/modelos.txt.gz) de la unión junto con su cubo. En conjunto aparecen 15.841 variables y 1.902 unidades. Los bits se leen desde el menos significativo, en orden creciente de identificador de variable.

Por tanto, para refutar otra hoja por esta vía hacen falta restricciones adicionales. La satisfacibilidad de la subfórmula deja abierta la situación de la fórmula completa. [`W.of_batches`](External/WTheorem.lean) permite elegir cortes T verificados diferentes para cada una de las 171 hojas. `W.of_files` admite un lote común de cortes y certificados por hoja.

## Reproducción de la reducción geométrica

Usar Lean 4.36.0, Python 3.10 o posterior y la revisión de Mathlib de [la auditoría](Auditoria-23.txt) ya compilada. Con las herramientas de [LRAT.md](LRAT.md), ejecutar desde la raíz del proyecto.

```sh
sha256sum --check --quiet tests/audit-26/fuentes.sha256
lake --no-ansi --wfail build
python3 -B tests/check_k_d2_trace.py tests/theta2610 --cnf .lake/original.cnf
SYM_PREFIX=.lake/original.cnf bash Continuous/check.sh ../mathlib4 --replay
bash tests/check_r3_schoenflies.sh ../mathlib4 --replay
```

Para repetir los cotejos con los módulos ya compilados, ejecutar primero el comando `source` que imprime el último script.

```sh
cnf=.lake/d2/rot1-with-cuts.cnf
bash tests/check_23.sh "$cnf"
lean -j1 -DwarningAsError=true --root=tests --run tests/CheckWLocal.lean "$cnf"
lean -j1 -DwarningAsError=true --root=tests tests/CheckWReduction.lean
```

## Reproducción de la contradicción local con Lean solo

Esta parte verifica la incompatibilidad de las 14.202 premisas con el cubo original y puede ejecutarse sin Mathlib ni Schönflies. La justificación geométrica de las premisas forma parte del procedimiento anterior. El siguiente bloque usa Bash y compila en serie para limitar la memoria.

```bash
set -e
lake --no-ansi --wfail build Db666Verify.Theta2610CubeCover293
ulimit -s 65536
out=$(mktemp -d)
export LEAN_PATH="$out:$PWD/.lake/build/lib/lean"
export LEAN_NUM_THREADS=1
for m in LRup LInput LPack QSegment WHolds WSeed WOrigin WHistory WStep{00..27} WProof
do
  lean -j1 -DwarningAsError=true --root=Continuous -o "$out/$m.olean" "Continuous/$m.lean"
  leanchecker -v "$m"
done
lean -j1 -DwarningAsError=true --root=tests tests/CheckWHolds.lean
lean -j1 -DwarningAsError=true --root=tests tests/CheckWLocal.lean
```

Se puede reproducir por separado la búsqueda de la traza original con [el guion del piloto](tests/piloto-23/replay.sh) y CaDiCaL 2.1.2. La formalización actual usa [w_steps.py](tests/w_steps.py) para generar los bloques y su historial.

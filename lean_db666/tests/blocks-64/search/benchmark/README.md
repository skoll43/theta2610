# Comparación LRAT de las hojas 97 y 117

La comparación suma dos búsquedas independientes y las compara con una búsqueda sobre los literales comunes a ambos cubos. Las tres usan una única configuración de CaDiCaL 2.1.2, el mismo archivo base de 604.230 cláusulas, el mismo orden inicial de cláusulas y los mismos parámetros de reducción. Las hojas se reconstruyen en el orden exacto del manifiesto.

    97    -19 87  1917 96 -28 5 -86 -14
    117   -19 87 -1917  5 96 -86 -28 -14
    común -19 87       96 -28 5 -86 -14

El orden del cubo común sigue el de 97. Los cinco signos que efectivamente usa su certificado son -19, 96, -28, 5, -14. Al trasladarlos a las entradas originales corresponden a los índices siguientes, de acuerdo con el manifiesto y la reproyección verificada de tests/b_pair.py.

    97    604231 604234 604235 604236 604238
    117   604231 604235 604237 604234 604238

## Reproducción desde la raíz del proyecto Lean

    bash tests/blocks-64/search/benchmark/run.sh /tmp/replay-97-117 ../lean-4.36.0-linux/bin/cadical
    diff -u tests/blocks-64/search/benchmark/metrics.csv /tmp/replay-97-117/metrics.csv
    diff -u tests/blocks-64/search/benchmark/comparison.csv /tmp/replay-97-117/comparison.csv

Elige un directorio de resultados nuevo. El programa reproduce las tres búsquedas. Si ya tienes la búsqueda conjunta completa de `reproduce.sh`, indica su directorio con `THETA_PAIR` para reutilizarla. Se usó esa opción al medir las búsquedas individuales.

Las dependencias del directorio padre son base.py, choose.py, reduce.py, pack.py, minimal.py, reproduce.sh, inputs.sha256 y results.sha256. La reproyección usa `tests/b_pair.py` en el proyecto. Se necesitan los scripts del proyecto citados en inputs.sha256, sus importaciones, los datos rot1, la CNF combinada del proyecto, el ejecutable nativo .lake/build/bin/lrat_check_fast y el binario exacto de CaDiCaL. Las huellas de los certificados se incluyen en metrics.csv. No es necesario distribuir las copias temporales de las fórmulas.

## Métricas y límites

Cada fila de metrics.csv corresponde a un certificado en formato ASCII. Las columnas additions e hints cuentan las adiciones y las referencias de sus justificaciones. Los comandos de borrado se cuentan aparte en delete_lines. La columna bytes sí incluye la totalidad del archivo. Las filas raw describen la salida bruta del solver. Su tamaño incluye líneas posteriormente descartadas. Se validaron con lrat_check_fast las pruebas desde first hasta final. El control en Python de las listas de literales con duplicados se aplica a final.

- first retiene los ancestros de la contradicción y renumera las adiciones sin saltos.
- best elige la mejor corrida según el mismo criterio entre 24 rondas encadenadas por búsqueda. El generador fija la semilla 9701170+k y conserva el orden ascendente en k=0 y k=5. Se sigue la regla de selección de reduce.py, con la misma secuencia de opciones para todas las fórmulas.
- partial usa dos rondas de inline y factor de q_share.py. shared0 y shared1 añaden una y dos rondas, respectivamente, de shortcuts e inline. Se usa 640 como límite en las llamadas a inline.
- final elimina las unidades sin referencias y traduce los índices. La tabla de soporte contiene las unidades en el orden efectivamente utilizado, salvo raw donde el campo se deja vacío.

En comparison.csv el porcentaje de ahorro es (suma de las dos hojas − coste conjunto) / suma de las dos hojas × 100. El coste conjunto presupone guardar o comprobar una sola prueba y aplicar inclusión de cubos. Si se distribuye una copia reproyectada por hoja, hay que contabilizar las dos copias. El ensayo corresponde a una pareja elegida y a estas opciones. No estima el ahorro sobre otras parejas, la memoria en el kernel ni el tiempo de una demostración formal.

## Resultado final

| Prueba | Bytes | Adiciones | Pistas |
|---|---:|---:|---:|
| 97 | 1.416.806 | 7.397 | 162.520 |
| 117 | 1.205.599 | 6.587 | 135.633 |
| Suma individual | 2.622.405 | 13.984 | 298.153 |
| Una prueba compartida | 1.360.492 | 7.094 | 153.531 |
| Ahorro | 48,12 % | 49,27 % | 48,51 % |

La selección eligió la ronda 23 para 97, la 14 para 117 y la 17 para la pareja. Los certificados individuales conservan, respectivamente, 1917 y −1917 entre sus seis unidades. La prueba compartida elimina ambas decisiones y conserva cinco unidades. Ninguno de los tres certificados finales produjo fallos al simular las pistas con los literales duplicados.

Con dos copias reproyectadas de la prueba común los totales serían 2.720.984 bytes, 14.188 adiciones y 307.062 pistas. En ese escenario distribuir los dos certificados individuales costaría menos. El ahorro de la tabla se obtiene al conservar una sola prueba compartida.

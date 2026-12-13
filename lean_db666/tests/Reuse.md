# Reutilizar una refutación LRAT de rot1

Una prueba para un cubo puede servir para otro que contenga las unidades que realmente intervienen en la refutación. Se conserva el signo de cada literal. Una unidad adicional del destino puede ocupar otra posición o no intervenir en ningún paso. El programa comprueba cada fórmula y cada prueba antes de guardar los resultados.

Ejecuta los ejemplos desde la raíz del proyecto con Python 3.10 o posterior. Se necesitan la base combinada en .lake/d2/rot1-with-cuts.cnf y el verificador nativo en .lake/build/bin/lrat_check_fast. La opción --combined permite elegir otra ubicación para la misma base. No se necesita resolver otra vez el problema SAT.

## Proyectar la pareja

El certificado de la pareja se generó con las unidades ordenadas −19, 96, −28, 5, −14. El bloque 26 usa siete unidades. Cada hoja original usa ocho.

    python3 -B tests/c_reuse.py tests/blocks-64/pair.lrat \
        --source pair --blocks 26 --leaves 97 117 --out /tmp/reuso-pareja

El programa escribe shared.lrat, shared.lits, block_26.lrat, leaf_97.lrat y leaf_117.lrat. Las cuatro pruebas tienen 7.094 adiciones y 153.531 pistas. Las proyecciones coinciden byte por byte con las obtenidas mediante tests/b_pair.py.

También se puede partir del certificado ampliado del bloque. Se eliminan las unidades −86 y 87 y se conserva el orden de las cinco restantes en el bloque. Las dos hojas resultantes vuelven a ser idénticas.

    python3 -B tests/c_reuse.py /tmp/reuso-pareja/block_26.lrat \
        --source block_26 --leaves 97 117 --out /tmp/reuso-bloque
    cmp /tmp/reuso-pareja/leaf_97.lrat /tmp/reuso-bloque/leaf_97.lrat
    cmp /tmp/reuso-pareja/leaf_117.lrat /tmp/reuso-bloque/leaf_117.lrat

## Encontrar otros destinos

La hoja 290 aporta once unidades. Su refutación usa solo 15 y −20. Hay 26 hojas del manifiesto que contienen ambos literales, incluida la de origen. La opción --all comprueba cada certificado resultante.

    python3 -B tests/c_reuse.py tests/audit-triangulos/units/leaf_290.lrat \
        --source leaf_290 --all --out /tmp/reuso-290

Para utilizar una fórmula propia, indica los literales en el orden exacto en el que se añadieron como cláusulas unitarias a la base. Por ejemplo, la siguiente orden intercambia las dos unidades de la prueba reducida.

    python3 -B tests/c_reuse.py /tmp/reuso-290/shared.lrat \
        --source-lits 15 -20 --target-lits -20 15 --out /tmp/reuso-invertido

El ejemplo siguiente debe terminar con código distinto de cero. El destino tiene 20 y falta −20. El programa no escribe la prueba.

    python3 -B tests/c_reuse.py tests/audit-triangulos/units/leaf_290.lrat \
        --source leaf_290 --target-lits 15 20 --out /tmp/reuso-rechazado

## Interfaz

| Opción | Función |
| --- | --- |
| --source pair | Usa las cinco unidades originales de tests/blocks-64/pair.lrat. |
| --source block_N | Usa el orden del bloque N entre 1 y 64. |
| --source leaf_N | Usa el orden de la hoja N entre 0 y 292. |
| --source-lits | Permite indicar las unidades originales en lugar de un origen por nombre. |
| --blocks y --leaves | Cada opción acepta una lista de números separados por espacios. |
| --target-lits | Añade un destino explícito. Se guarda como target.lrat. |
| --all | Selecciona todos los bloques y hojas compatibles. Se usa sin otros destinos. |
| --out | Indica dónde escribir los resultados. Un fichero existente solo se admite si ya tiene el contenido esperado. |

Sin destinos se guardan únicamente la prueba normalizada shared.lrat y las unidades compartidas shared.lits. La lista de destinos compatibles se imprime siempre. Los cubos personalizados admiten las variables primarias 1 a 1.938, cada una como máximo una vez.

## Qué se verifica

1. Se valida la huella del manifiesto y la de la base de 604.230 cláusulas. Se comparan las 293 fórmulas con las huellas del manifiesto. Para los bloques se valida el SHA-256 de la concatenación de los 64 resúmenes binarios SHA-256 del DIMACS, en orden de bloque. La referencia se calculó a partir de las unidades de bloques.csv y el programa reconstruye las mismas fórmulas desde picked.json.
2. Se comprueba el LRAT original con lrat_check_fast. Se admite el formato ASCII con adiciones RUP de identificadores estrictamente crecientes, pistas positivas, borrados opcionales y una sola cláusula vacía como última adición. Las pistas RAT negativas se rechazan.
3. Se recorre el grafo de dependencias hacia atrás desde la contradicción. En cada paso conservado se repite la propagación y se retiran razones innecesarias mediante q_share.ordered. Se vuelve a recortar el grafo. El soporte obtenido depende de la prueba concreta y podría existir una refutación que requiera menos unidades.
4. Se mantienen los identificadores de la base y se traducen las unidades por literal con signo. Las adiciones se numeran consecutivamente tras las unidades del destino. El verificador comprueba el resultado contra el DIMACS exacto de cada cubo. Se imprimen las huellas de la fórmula y del certificado. En cubos personalizados, la huella identifica la fórmula construida por el usuario y carece de referencia histórica.
5. El resultado acredita una ejecución del verificador nativo. La integración de una prueba en el kernel de Lean y el recuento de hojas cerradas se realizan por separado.

## Repetir los controles

    python3 -B tests/c_reuse.py --self-test > /tmp/reuso.txt
    cmp tests/audit-26/reuso.txt /tmp/reuso.txt

El control vuelve a proyectar la pareja desde el bloque 26, comprueba las 26 hojas compatibles con la refutación de la 290, ensaya un paso descartable con borrado y una pista redundante, intercambia las posiciones de las dos unidades y rechaza dos destinos que omiten −20 o lo sustituyen por 20.

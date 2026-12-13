# Θ(2,6,10) · Una prueba para las hojas 97 y 117

[Explorador](Bloques-63.html) · [Teorema](External/C26Theorem.lean) · [Firmas](tests/audit-26/enunciados.txt) · [Auditoría](Auditoria-26.txt)

**Lean 4 descarta el bloque 26 con una sola prueba de cinco signos.** Las hojas 97 y 117 son sus dos ramas. Quedan descartadas 124 de las 293 hojas originales y las 169 pendientes se agrupan exactamente en 63 bloques. Para demostrar la inexistencia global aún hay que refutar esa región.

## La reducción geométrica

```lean
theorem Concrete.theta_after_block26 (U : TopologicalS2Thrackle Concrete.model theta2610SimpleGraph) :
    ∃ a : Assign, ThetaT.Model a ∧ C26.cut.eval a = true ∧
    (∃ p ∈ C26.remaining, cubeSat a p.2 = true) ∧ B.Covers C26.blocks a
```

El único supuesto es el dibujo en la esfera concreta. Se usa una carta normalizada y se obtiene **una misma asignación** para el modelo, la cláusula deducida y las dos coberturas. Para transportar la demostración a otro modelo de esfera hace falta una realización geométrica. El enunciado más corto [`Concrete.theta_blocks63`](External/C26Theorem.lean) da directamente la reducción por bloques.

Las hojas coinciden en siete signos y solo difieren en la variable 1917. El certificado tampoco necesita las unidades −86 y 87. Al refutar juntos los cinco signos restantes se obtiene una cláusula que debe cumplir la asignación normalizada.

| Objeto | Literales |
|---|---|
| Bloque 26 | 5, −14, −19, −28, −86, 87, 96 |
| Hoja 97 | Los siete del bloque y 1917 |
| Hoja 117 | Los siete del bloque y −1917 |
| Conjunción refutada | −19, 96, −28, 5, −14 |
| Cláusula deducida | 19 ∨ −96 ∨ 28 ∨ −5 ∨ 14 |

La [prueba de correspondencia](Continuous/C26Targets.lean) identifica todos los destinos de esos cinco signos en el catálogo anterior. El [teorema de reutilización](Continuous/CReuse.lean) solo requiere que las asignaciones compartan las variables primarias. Cada tabla de prueba puede tener sus propios valores auxiliares. La [aplicación al dibujo](Continuous/C26After.lean) deriva la exclusión del bloque y de las dos hojas sin asumir la autenticidad de un archivo.

## Qué comprueba el kernel

El [certificado común](tests/blocks-64/pair.lrat) contiene 7.094 adiciones RUP y 153.531 pistas. La prueba individual de cada rama requería 7.397 y 6.587 adiciones en el [ensayo controlado](tests/blocks-64/search/benchmark/README.md). Se ahorran 6.890 adiciones, el 49,27 % en esta pareja. La prueba compartida ocupa 1.360.492 bytes.

1. [C26Origin](Continuous/C26Origin.lean) identifica las entradas locales con la tabla seleccionada y las cinco cláusulas unitarias.
2. [C26Proof](Continuous/C26Proof.lean) encadena 35 segmentos. Cada segmento verifica las dependencias que utiliza, sus inferencias y las filas que publica. El último acredita la cláusula vacía.
3. [C26Model](Continuous/C26Model.lean) demuestra la igualdad exacta de la tabla con las seis familias de premisas geométricas, conservando sus índices y signos. El [lema de composición](Continuous/WSource.lean) proporciona la extensión común que satisface esas filas y conserva las 1.938 variables primarias.
4. [C26Frontier](Continuous/C26Frontier.lean) retira exactamente el bloque 26 y las dos hojas. Los otros 63 bloques son incompatibles con el eliminado. Sus 169 hojas se cubren en ambas direcciones para toda asignación booleana. Una cobertura exacta de menos de 63, unida al bloque 26, contradiría la [cota anterior de 64](Continuous/BMinimum.lean).

| Familia | Filas |
|---|---:|
| Orden | 1.214 |
| K | 5.845 |
| D2 | 8.591 |
| K₁,₃ | 1.643 |
| Simetría | 4 |
| Triángulos | 33 |
| **Total** | **17.330** |

El mínimo es para una unión exacta de cubos de literales. Se pueden buscar refutaciones más generales que incluyan zonas ya descartadas. [`C26.of_cover`](External/C26Theorem.lean) admite esa estrategia. [`C26.redundant`](Continuous/C26Database.lean) demuestra que en los 63 bloques presentes las propias unidades ya implican la cláusula deducida. La base estándar basta para ellos.

## Automatización y controles

El [catálogo](tests/audit-26/bloques.csv) conserva los números originales, con el hueco en el 26. La [asignación](tests/audit-26/asignacion.csv) abarca 167 hojas enteras y cuatro ramas que proceden de dividir las hojas 84 y 246. La hoja original 26 sigue pendiente en el bloque 3.

La [herramienta de reutilización](tests/Reuse.md) extrae los literales necesarios, localiza los destinos compatibles y traduce los identificadores de las pistas. El [generador de lotes](tests/c_batch.py) produce las premisas, los segmentos y un teorema que identifica y excluye los destinos del catálogo de 64 bloques. El [lote de control](tests/CheckC26Batch.lean) recupera automáticamente el bloque 26 y sus dos hojas. Como prueba adicional, un certificado previo de la hoja 290 se proyectó a 26 hojas ya descartadas. No se suman nuevamente al recuento.

La [comprobación de modelos parciales](tests/c_models.py) reunió las 31.146 premisas anteriores y las 17.330 nuevas, con 6.787 compartidas. Cada una de las 169 hojas aún tiene un [modelo](tests/audit-26/modelos.txt.gz) sobre la unión de 41.689 filas. Esas asignaciones también cubren los 63 bloques. Para refutar cualquiera de ellos por esta vía hay que incorporar restricciones adicionales. La fórmula completa contiene 604.230 filas y su satisfacibilidad no se deduce de este control.

## Piloto del bloque 21

El [certificado comprimido](tests/piloto-b21/block_21.lrat.gz) fue aceptado por el verificador ejecutable con las unidades del bloque en el orden del catálogo. Cinco signos bastan para aplicarlo a las hojas 104, 123, 173, 174, 175, 201, 202, 222, 223 y 278. La [medición](tests/audit-26/piloto21.txt) da 305.113 adiciones y 5.945.042 pistas. La prueba utiliza 225.561 filas de la base, incluidas 563 de Reidemeister III. Se conservó la primera prueba verificada y se interrumpió la búsqueda adicional de compresión.

**Las diez hojas siguen abiertas en Lean.** El generador de seis familias rechaza tablas que requieran filas de Reidemeister III. Para este piloto se puede ampliar la justificación geométrica o buscar una prueba reducida que evite esas filas. Los costes del piloto y del bloque 26 corresponden a etapas de compresión diferentes.

## Reproducción

Con Lean 4.36.0, Python 3.10 o posterior y [Mathlib preparado](D2-01.md#reproducción), desde la raíz del proyecto.

```bash
sha256sum --check --quiet tests/audit-26/fuentes.sha256
lake --no-ansi --wfail build
python3 -B tests/check_k_d2_trace.py tests/theta2610 --cnf .lake/original.cnf
SYM_PREFIX=.lake/original.cnf bash Continuous/check.sh ../mathlib4 --replay
bash tests/check_r3_schoenflies.sh ../mathlib4 --replay
```

Con los módulos y la CNF ya compilados, ejecutar el comando `source` que imprime la última orden. Los controles de esta etapa se pueden repetir por separado.

```bash
ulimit -s 65536
cnf=.lake/d2/rot1-with-cuts.cnf
bash tests/check_26.sh "$cnf"
lean -j1 -DwarningAsError=true --root=tests --run tests/CheckC26Local.lean "$cnf"
lean -j1 -DwarningAsError=true --root=tests tests/CheckC26Reduction.lean
```

Para reconstruir el lote en una carpeta nueva, con verificación estricta y reproducción independiente, usar la opción `--verify`. Sin ella se generan los candidatos y se comprueba el LRAT con el ejecutable. El generador necesita la ruta de Lean preparada como en la sección anterior.

```bash
out=$(mktemp -d)
python3 -B tests/c_batch.py tests/blocks-64/pair.lrat "$out/lote" \
  --prefix C26 --unit -19 96 -28 5 -14 --verify
```

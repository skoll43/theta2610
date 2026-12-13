#!/usr/bin/env python3
"""From project root, run python3 -B tests/c_explore.py Bloques-63.html."""

import argparse
import csv
from hashlib import sha256
import json
from pathlib import Path

from check_rot1_manifest import MANIFEST, MANIFEST_SHA256, TESTS, check


def table(path):
    with (TESTS / path).open(encoding='utf-8', newline='') as f:
        return list(csv.DictReader(f))


def numbers(value):
    return list(map(int, value.split()))


def catalogue():
    """Check the live frontier independently of the historical block on display."""
    raw = (TESTS / 'theta2610/rot1' / MANIFEST).read_bytes()
    check(sha256(raw).hexdigest() == MANIFEST_SHA256, 'Wrong leaf catalogue')
    leaves = {row['leaf_idx']: row['lits'] for row in json.loads(raw)['leaves']}
    check(set(leaves) == set(range(293)), 'Missing leaves')

    pending = table('audit-26/pendientes.csv')
    routes = {int(r['hoja']): [] for r in pending}
    check(len(routes) == len(pending) == 169, 'Wrong frontier')
    check(all(leaves[int(r['hoja'])] == numbers(r['unidades']) for r in pending), 'Wrong units')
    check(set(routes).isdisjoint({97, 117}), 'Unexpected pending pair')

    def block(row):
        literals, full, part = (numbers(row[k]) for k in
                                ('unidades', 'hojas_enteras', 'hojas_parciales'))
        check(len(full) == int(row['cantidad_enteras']), 'Missing complete leaf')
        return literals, full, part

    rows = table('audit-26/bloques.csv')
    blocks = {int(r['bloque']): block(r) for r in rows}
    check(len(rows) == 63 and set(blocks) == set(range(1, 65)) - {26}, 'Wrong block IDs')
    check(len(blocks[21][1]) == 10, 'Block 21 must cover ten leaves')
    for k, (xs, full, part) in blocks.items():
        complete = {i for i in routes if set(xs) <= set(leaves[i])}
        compatible = {i for i in routes if all(-x not in leaves[i] for x in xs)}
        check(sorted(full) == sorted(complete) and sorted(part) == sorted(compatible - complete),
              f'Coverage mismatch in block {k}')

    paths = table('audit-26/asignacion.csv')
    check(len(paths) == 171, 'Wrong route count')
    for r in paths:
        i, k = int(r['hoja']), int(r['bloque'])
        extra = int(r['literal_adicional'] or 0)
        check(i in blocks[k][2 if extra else 1], 'Wrong destination')
        check(extra not in leaves[i] and -extra not in leaves[i], 'Repeated literal')
        check(set(blocks[k][0]) <= set(leaves[i] + [extra]), 'Missing literal')
        routes[i].append([k, extra])
    split = {i: sorted(x for k, x in rs) for i, rs in routes.items()
             if len(rs) != 1 or rs[0][1]}
    check(split == {84: [-67, 67], 246: [-4, 4]}, 'Wrong branches')
    check({k for rs in routes.values() for k, _ in rs} == set(blocks), 'Unused block')

    # The closed example is deliberately outside the 63 blocks and the 171 routes.
    history = next(r for r in table('blocks-64/bloques.csv') if r['bloque'] == '26')
    blocks[26] = block(history)
    support = [-19, 96, -28, 5, -14]
    check(blocks[26][1:] == ([97, 117], []), 'Wrong historical block')
    check(set(support) < set(blocks[26][0]) == set(leaves[97]) & set(leaves[117]),
          'Wrong shared signs')
    check({i for i, xs in leaves.items() if set(support) <= set(xs)} == {97, 117},
          'Wrong historical leaves')
    return dict(blocks=blocks, leaves=leaves, routes=routes, support=support)


PAGE = r'''<!doctype html>
<html lang="es">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Θ(2,6,10) · 63 bloques pendientes</title>
<style>
:root{color-scheme:light;--ink:#133536;--quiet:#506664;--paper:#f5f6f1;--edge:#d9e2dd;--leaf:#314f87}
*{box-sizing:border-box}body{margin:0;background:var(--paper);color:var(--ink);font:15px/1.45 system-ui,sans-serif}
h1,h2,p{margin:0}h1{font-size:clamp(25px,3vw,40px);line-height:1.15;letter-spacing:-.045em}
h2{font-size:22px;letter-spacing:-.035em}strong{font-weight:680}main,.top{width:min(1180px,94%);margin:auto}
.flex,.top,.wrap,.tools,.brand,.pairRow{display:flex;align-items:center;gap:10px}
.flex,.top,.tools{justify-content:space-between}.wrap,.tools,.flex,.pairRow{flex-wrap:wrap}.wrap{gap:6px}
button,input{font:inherit;color:inherit}button{cursor:pointer;border:1px solid transparent;background:#edf3ef;border-radius:8px;padding:.44em .74em;font-weight:650}
button:not(:disabled):hover{box-shadow:inset 0 0 0 2px #208974}
button:focus-visible,input:focus-visible{outline:3px solid #d97613;outline-offset:2px}button:disabled{opacity:.35;cursor:default}
header{background:#0e3437;color:white}.top{padding:25px 0}.brand{gap:18px}.top svg{width:82px}
.kicker{font:700 12px/1.6 ui-monospace,monospace;letter-spacing:1.4px;text-transform:uppercase}
.top .kicker{color:#abebd5;margin-bottom:4px}.top aside{width:326px;font-size:13px;color:#cfe1dc}.top strong{font-size:16px;color:white}
progress{display:block;width:100%;height:6px;border:0;border-radius:6px;background:#4e706f;margin:9px 0;overflow:hidden}
progress::-webkit-progress-bar{background:#4e706f}progress::-webkit-progress-value{background:#97e6c2}progress::-moz-progress-bar{background:#97e6c2}
.tools{margin:18px 0}.search{display:flex}.search input{padding:10px;width:190px;background:white;border:1px solid #c5d2ce;border-radius:9px 0 0 9px}
.search button{background:#244b79;color:white;border-radius:0 9px 9px 0}
.tools .wrap button{background:#fff;border-color:var(--edge);font-size:14px}.tools .wrap .star{background:#ffe6ab;border-color:#ecc87e;color:#5d4013}
.layout{display:grid;grid-template-columns:minmax(370px,.88fr) 1.36fr;align-items:start;gap:18px}
.card{background:white;border:1px solid var(--edge);box-shadow:0 3px 12px #193c3510;border-radius:18px;padding:clamp(15px,1.9vw,26px);min-width:0}
#map{display:grid;grid-template-columns:repeat(8,1fr);gap:6px;margin:18px 0 15px}
#map button{height:clamp(34px,3.2vw,42px);padding:0;position:relative;font:600 13px ui-monospace,monospace}
.i1{background:#edf3f0}.i2{background:#cce9df}.i3{background:#99d5c3}.i4{background:#68bda5}.i5{background:#23795f;color:#fff}
#map .closed{background:#ffdfa0;color:#5d4013;border-color:#e4ba66}
#map [aria-pressed=true]{outline-offset:1px;outline:2px solid #103538;box-shadow:inset 0 0 0 1px #103538}
#map .split:after,.dot{content:"";border-radius:50%;background:#c55c31;width:7px;height:7px;display:inline-block}
#map .split:after{position:absolute;right:2px;top:2px}.sample{display:inline-block;width:17px;height:11px;border-radius:2px}
.muted,footer{color:var(--quiet);font-size:13px}.line{border-top:1px solid #e1e8e3;margin-top:16px;padding-top:14px}
.pill{background:#e6f2ec;color:#125548;border-radius:18px;padding:6px 10px;font-size:12px;font-weight:680}
.pill.done{background:#fff0cd;color:#745016}.label{display:block;font-weight:650;font-size:14px;margin:16px 0 8px}
.lit,.id{display:inline-block;border-radius:6px;padding:5px 8px;font:600 14px ui-monospace,monospace;white-space:nowrap}
.neg{background:#faeae5;color:#913928}.pos{background:#dcf2ed;color:#116456}.lit.other{background:#f2f2f0;color:#606f6d}
.id{background:#eaf0fb;color:var(--leaf)}.id.active{background:#20497c;color:#fff}.id.part{border:1px dashed #526ca3}
.example,.route{background:#fff6df;border-radius:12px;padding:16px;margin-top:16px;color:#5a4019;font-size:14px}
.example p,.route p{margin:7px 0}.example .lit,.route button{background:white}.example strong,.route strong{font-size:16px}
.route{background:#f0f5fb;color:#173e60}.route button{border:1px solid #d5e0e7}.route .chosen{color:white;background:#234d7c}
.pending{background:#edf6f2;color:#134e46}.note{margin-top:12px}.error{margin-bottom:14px;color:#823711;font-weight:600}
footer{margin:17px 0 23px}#detail{scroll-margin-top:10px}.pairRow{gap:7px;margin-top:8px}
@media(max-width:855px){.top{display:block}.top aside{margin-top:17px;width:100%}.layout{grid-template-columns:1fr}
.tools{gap:10px}.top svg{width:60px}.brand{gap:10px}.tools .wrap button{font-size:13px}.card{padding:16px}
#detail{grid-row:1}#map button{height:38px}}
@media(max-width:480px){.top svg{display:none}.flex{gap:6px}#map{gap:5px}.tools .wrap button{padding:7px}
.search{width:100%}.search input{flex:1;min-width:0}#map button{font-size:12px}h2{font-size:20px}.lit,.id{font-size:13px}}
</style>
</head>
<body>
<header><div class="top"><div class="brand">
<svg aria-hidden="true" viewBox="0 0 100 96" fill="none" stroke="#a2edd2" stroke-width="3"><path d="M10 48C10 0 90 0 90 48S10 96 10 48ZM10 48H90"/><g fill="#ffdc91" stroke="none"><circle cx="10" cy="48" r="6"/><circle cx="90" cy="48" r="6"/></g></svg>
<div><div class="kicker">Thrackles · Θ(2,6,10) · rot1</div><h1>169 hojas en 63 bloques</h1></div></div>
<aside><strong>124 de 293 hojas descartadas en Lean</strong>
<progress value="124" max="293" aria-label="Hojas descartadas">124 de 293</progress>
Quedan 169 hojas pendientes de demostración.</aside></div></header>
<main>
<div class="tools">
<form class="search" id="search"><input id="q" type="text" inputmode="numeric" maxlength="5" placeholder="N.º de hoja · 0 a 292" aria-label="Número de hoja de 0 a 292"><button>Buscar hoja</button></form>
<div class="wrap"><button class="star" data-block="26">Bloque 26 · resuelto</button>
<button data-block="21">Bloque 21 · pendiente</button>
<button data-leaf="84">Hoja 84 · dos ramas</button><button data-leaf="246">Hoja 246 · dos ramas</button></div>
</div>
<div id="msg" role="status"></div>
<div class="layout">
<section class="card">
<div class="flex"><h2>Mapa de bloques</h2><span class="pill">63 pendientes</span></div>
<p class="muted note">B indica un bloque. H indica una hoja. Cada serie tiene su propia numeración.</p>
<div id="map" aria-label="Elegir bloque"></div>
<div class="wrap muted">1 hoja <span class="sample i1"></span><span class="sample i2"></span><span class="sample i3"></span><span class="sample i4"></span><span class="sample i5"></span> 10 hojas completas</div>
<p class="note muted"><span class="dot"></span> Las ramas de H84 y H246 llegan a cuatro bloques.</p>
<p class="note muted">B26 aparece en dorado como caso resuelto. Se conserva su número y queda fuera de los 63 pendientes.</p>
<div class="line"><strong>167 hojas enteras + 2 divididas</strong>
<p class="muted">Hay 171 rutas. Cada hoja dividida tiene una rama por cada signo posible de una variable adicional.</p></div>
</section>
<section class="card" id="detail" aria-live="polite"></section>
</div>
<footer class="flex"><span>Datos de rot1 · Catálogo de bloques y asignaciones</span><span>Consulta sin conexión</span></footer>
</main>
<script>
'use strict';
const {blocks, leaves, routes, support} = __CATALOGUE__;
const el = id => document.getElementById(id);
const sign = x => x > 0 ? '+' + x : '−' + (-x);
const badges = (xs, main=xs) => xs.map(x => {
  const color = !main.includes(x) ? 'other' : x > 0 ? 'pos' : 'neg';
  return '<span class="lit ' + color + '">' + sign(x) + '</span>';
}).join('');
const closed = 26;
const splitBlocks = new Set(Object.values(routes).flat().filter(r => r[1]).map(r => r[0]));

function drawMap(active) {
  el('map').innerHTML = Object.keys(blocks).map(Number).map(k => {
    const n = blocks[k][1].length;
    const shade = n < 3 ? n : n < 5 ? 3 : n < 8 ? 4 : 5;
    const title = 'Bloque ' + k + ' · ' + (k === closed ? 'resuelto' : n + (n === 1 ? ' hoja completa' : ' hojas completas'));
    const style = k === closed ? 'closed' : 'i' + shade + (splitBlocks.has(k) ? ' split' : '');
    return '<button data-block="' + k + '" title="' + title + '" aria-label="' + title +
      '" aria-pressed="' + (active === k) + '" class="' + style + '">B' + k + '</button>';
  }).join('');
}

function chips(xs, active=null, partial=false) {
  return xs.map(i => '<button class="id ' + (partial ? 'part ' : '') + (active === i ? 'active' : '') +
    '" data-leaf="' + i + '" aria-label="Ver hoja ' + i + '">H' + i + '</button>').join('');
}

function route(i, k) {
  const choices = routes[i] || [[closed, 0]];
  const split = choices.length === 2;
  const label = k === closed ? 'descartada' : split ? 'dos ramas' : 'asignación directa';
  const text = split ? 'Selecciona el signo adicional para cambiar de bloque.' :
    'Los literales de esta hoja incluyen todos los del bloque ' + k + '.';
  const buttons = choices.map(([b, x]) =>
    '<button class="' + (b === k ? 'chosen' : '') + '" data-block="' + b + '" data-route="' + i +
    '">' + (x ? sign(x) : 'Hoja entera') + ' → Bloque ' + b + '</button>').join('');
  return '<div class="route"><strong>Hoja ' + i + ' · ' + label + '</strong><p>' + text +
    '</p><div class="wrap">' + buttons + '</div><span class="label">Literales de la hoja en orden original</span>' +
    '<div class="wrap">' + badges(leaves[i], blocks[k][0]) + '</div>' +
    '<p class="muted">El gris indica los literales que quedan fuera del bloque seleccionado.</p></div>';
}

function example(k) {
  if (k === closed) {
    return '<div class="example"><strong>Una refutación para dos hojas</strong>' +
      '<p>La hoja 97 añade +1917 y la hoja 117 añade −1917. Ambas comparten los siete literales de B26.</p>' +
      '<p>El kernel de Lean verificó que ningún dibujo normalizado de rot1 que cumpla las condiciones de paridad puede reunir estos cinco signos.</p>' +
      '<div class="wrap">' + badges(support) + '</div>' +
      '<p>La misma prueba descarta las dos hojas sin decidir el signo de 1917.</p>' +
      '<p><b>7.094 pasos LRAT compartidos · 153.531 pistas</b></p></div>';
  }
  if (k === 21) {
    return '<div class="example pending"><strong>Diez hojas completas por demostrar</strong>' +
      '<p>Las diez hojas contienen los siete literales de B21. Una refutación de este bloque descartaría las diez a la vez.</p>' +
      '<p>La demostración formal sigue pendiente. Estas hojas se cuentan entre las 169 restantes.</p></div>';
  }
  return '<p class="muted line">Selecciona una hoja para ver su asignación. La demostración formal de este bloque sigue pendiente.</p>';
}

function render(k=closed, i=null, jump=false) {
  const [units, whole, part] = blocks[k];
  const done = k === closed;
  el('q').value = i ?? '';
  el('msg').innerHTML = '';
  drawMap(k);
  let h = '<div class="flex"><div><h2>Bloque ' + k + '</h2></div><div class="wrap">' +
    (done ? '<span class="pill done">Resuelto en Lean</span>' : '<span class="pill">Pendiente</span>') +
    '<button data-block="' + (k - 1) + '" ' + (k === 1 ? 'disabled' : '') + ' aria-label="Bloque anterior">←</button>' +
    '<button data-block="' + (k + 1) + '" ' + (k === 64 ? 'disabled' : '') + ' aria-label="Bloque siguiente">→</button></div></div>';
  if (i !== null) h += route(i, k);
  h += '<span class="label">Literales del bloque · ' + units.length + '</span><div class="wrap">' +
    badges(units) + '</div><span class="label">Hojas completas · ' + whole.length +
    '</span><div class="wrap">' + chips(whole, i) + '</div>' +
    '<span class="label">Hojas parciales · ' + part.length + '</span>';
  if (!part.length) h += '<p class="muted">No hay solapamientos parciales.</p>';
  else {
    for (const x of part) {
      const assigned = routes[x].find(([b]) => b === k);
      h += '<div class="pairRow">' + chips([x], i, true) +
        (assigned ? '<strong>Rama ' + sign(assigned[1]) + ' → B' + k + '</strong>' :
          '<span class="muted">Se asigna entera al bloque ' + routes[x][0][0] + '</span>') + '</div>';
    }
  }
  el('detail').innerHTML = h + example(k);
  if (jump && matchMedia('(max-width:855px)').matches) el('detail').scrollIntoView();
}

function leaf(i) {
  if (!Number.isInteger(i) || !Object.hasOwn(leaves, i)) {
    el('msg').innerHTML = '<div class="error">Introduce un número de hoja entre 0 y 292.</div>';
    return;
  }
  if (routes[i]) return render(routes[i][0][0], i, true);
  if (blocks[closed][1].includes(i)) return render(closed, i, true);
  el('q').value = i;
  el('msg').innerHTML = '';
  drawMap(null);
  el('detail').innerHTML = '<div class="flex"><h2>Hoja ' + i + '</h2><span class="pill done">Descartada en Lean</span></div>' +
    '<p class="note">Esta hoja ya estaba descartada antes de resolver el bloque 26. No tiene una ruta pendiente.</p>' +
    '<span class="label">Literales de la hoja en orden original</span><div class="wrap">' + badges(leaves[i]) +
    '</div><div class="wrap line"><button data-block="26">Ver bloque 26</button><button data-block="21">Ver bloque 21</button></div>';
}

document.addEventListener('click', event => {
  const button = event.target.closest('button');
  if (!button || button.disabled) return;
  const d = button.dataset;
  if (d.leaf !== undefined) leaf(+d.leaf);
  else if (d.block) render(+d.block, d.route === undefined ? null : +d.route, true);
});
el('search').onsubmit = event => {
  event.preventDefault();
  const text = el('q').value.trim();
  leaf(/^[0-9]{1,3}$/.test(text) ? +text : NaN);
};
render();
</script>
</body></html>
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    data = json.dumps(catalogue(), separators=(',', ':'), sort_keys=True)
    args.output.write_text(PAGE.replace('__CATALOGUE__', data), encoding='utf-8')


if __name__ == '__main__':
    main()

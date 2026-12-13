"""From the project root, run python3 tests/b_explore.py Bloques-64.html."""
from pathlib import Path
import csv, json, sys

def read(path):
    with (Path('tests')/path).open() as f: return list(csv.DictReader(f))
def nums(row,key): return list(map(int,row[key].split()))
blocks={int(r["bloque"]):[nums(r,k) for k in ("unidades","hojas_enteras","hojas_parciales")] for r in read('blocks-64/bloques.csv')}
leaves={int(r["hoja"]):[nums(r,"unidades"),[]] for r in read('audit-23/pendientes.csv')}
for row in read('blocks-64/asignacion.csv'):
    i,k,l=int(row['hoja']),int(row['bloque']),int(row['literal_adicional'] or 0)
    leaves[i][1].append([k,l])
    assert set(blocks[k][0])<=set(leaves[i][0]+[l])
    assert i in blocks[k][2 if l else 1]
assert len(leaves)==171 and list(blocks)==list(range(1,65))
assert {i for i,(_,r) in leaves.items() if len(r)==2}=={84,246}
for i,(ls,r) in leaves.items():
    assert r and len(r)<=2 and sum(a for _,a in r)==0
    assert all(-a not in ls and a not in ls for _,a in r)
for k,(us,full,part) in blocks.items():
    assert set(full)=={i for i,(v,r) in leaves.items() if set(us)<=set(v)}
    assert set(part)=={i for i,(v,r) in leaves.items() if i not in full and not set(us).intersection(-x for x in v)}
html='''<!doctype html>
<html lang="es"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Θ(2,6,10) · Explorador de bloques</title>
<style>
*{box-sizing:border-box}body{margin:0;background:#f5f5ef;color:#132f33;font:15px/1.45 system-ui,sans-serif}h1,h2,p{margin:0}button,input{font:inherit;color:inherit}button{cursor:pointer;border:0;background:#eaf1ef;border-radius:8px;padding:.45em .8em;font-weight:650}button:hover{box-shadow:inset 0 0 0 2px #128573}button:focus-visible,input:focus-visible{outline:3px solid #eb7d40;outline-offset:2px}main,.top{width:min(1160px,94%);margin:auto}header{background:#0d3136;color:white}.top,.flex{display:flex;align-items:center;justify-content:space-between;gap:14px}.top{padding:26px 0}h1{font-size:clamp(27px,3vw,39px);letter-spacing:-1.6px;line-height:1.15}h2{font-size:22px;letter-spacing:-.6px}.kicker{font:700 12px/1.6 ui-monospace,monospace;letter-spacing:1.3px;text-transform:uppercase}.top .kicker{color:#99e6cf;margin-bottom:4px}.brand{display:flex;gap:16px;align-items:center}.top aside{width:295px;font-size:13px;color:#cee2df}.top strong{font-size:16px;color:white}.meter{height:5px;margin:7px 0;background:#496367;border-radius:3px;overflow:hidden}.meter div{height:100%;width:41.638%;background:#94e9c4}.tools{margin:20px 0;flex-wrap:wrap}.search,.wrap{display:flex;align-items:center;gap:7px;flex-wrap:wrap}.search{gap:0}input{border:1px solid #c3d1c9;background:white;padding:10px;border-radius:8px 0 0 8px;width:202px}.search button{background:#135b53;color:#fff;padding:11px 15px;border-radius:0 8px 8px 0}.tools .wrap button{background:#fff;border:1px solid #d9ded8;font-size:14px}.tools .wrap .pair{background:#ffdf9f;border-color:#f6cd7a;color:#594014}
.layout{display:grid;grid-template-columns: minmax(336px, .85fr) 1.4fr;align-items:start;gap:20px}.card{background:white;border:1px solid #dee4dc;box-shadow:0 3px 9px #1c494309;border-radius:18px;padding:clamp(16px,2vw,26px);min-width:0}.grid{display:grid;grid-template-columns:repeat(8,1fr);gap:6px;margin:20px 0}.grid button{height:clamp(32px,3vw,42px);padding:0;position:relative;font:600 14px ui-monospace,monospace}.i1{background:#eaf1ee}.i2{background:#c6e7dc}.i3{background:#89d0bc}.i4{background:#50b89d}.i5{background:#278068;color:white}.grid .sel{background:#0d3136;color:white;outline-offset:1px;outline:2px solid #0d3136}.grid .dot:after{content:"";border-radius:50%;background:#ef9350;position:absolute;right:3px;top:3px;width:6px;height:6px}.muted,small,footer{color:#516866;font-size:13px}.line{border-top:1px solid #e1e8e3;margin:18px 0 14px;padding-top:14px}.pill{background:#e9f3ed;color:#185647;border-radius:18px;padding:6px 10px;font-size:12px;font-weight:650}.label{display:block;font-weight:650;font-size:14px;margin:16px 0 8px}.lit,.id{display:inline-block;border-radius:6px;padding:5px 8px;font:600 14px ui-monospace,monospace;white-space:nowrap}.neg{background:#faeae5;color:#883b28}.pos{background:#dcf2ed;color:#116456}.lit.other{background:#f2f2f0;color:#647574}.id{background:#edf0f7;color:#314776}.id.active{background:#154770;color:white}.id.part{border:1px dashed #936420;color:#815109;background:#fff5df}.example,.route{background:#fff6dc;border-radius:12px;padding:16px;margin-top:18px;color:#543e15;font-size:14px}.example p,.route p{margin:6px 0}.example .lit,.route button{background:white}.example strong{font-size:16px}.route{background:#f2f6f9;color:#173e54}.route button{border:1px solid #d5e0e7}.route .chosen{color:white;background:#164569}.legend{display:inline-block;width:17px;height:10px;border-radius:2px}.top svg{width:86px}.leafrow{display:flex;align-items:center;gap:8px;flex-wrap:wrap;margin-top:8px}.error{margin-bottom:16px;color:#734018;font-weight:600}footer{margin:18px 0 24px;display:flex;justify-content:space-between;gap:12px;flex-wrap:wrap}p{max-width:76ch}.footnote{margin-top:14px}#detail{scroll-margin-top:12px}button:disabled{opacity:.35;cursor:default}
@media(max-width:790px){.top{display:block}.top aside{margin-top:17px;width:100%}.layout{grid-template-columns:1fr}.tools{gap:10px}.grid{margin:12px 0}.top svg{width:60px}.brand{gap:10px}.tools .wrap button{font-size:13px}.card{padding:16px}#detail{grid-row:1}.grid button{height:38px}}
@media(max-width:440px){.top svg{display:none}.flex{gap:6px}.grid{gap:5px}.tools .wrap{gap:4px}.tools .wrap button{padding:7px}.search{width:100%;flex-wrap:nowrap}.search input{flex:1;min-width:0}.grid button{font-size:13px}h2{font-size:20px}}
</style>
<header><div class="top"><div class="brand">
<svg aria-hidden="true" viewBox="0 0 100 96" fill="none" stroke="#a2edd2" stroke-width="3"><path d="M10 48C10 0 90 0 90 48S10 96 10 48ZM10 48H90"/><g fill="#ffdc91" stroke="none"><circle cx="10" cy="48" r="6"/><circle cx="90" cy="48" r="6"/></g></svg>
<div><div class="kicker">Thrackles · Θ(2,6,10) · rot1</div><h1>171 hojas → 64 bloques</h1></div></div>
<aside><strong>122 de 293 hojas cerradas en Lean</strong><div class="meter"><div></div></div>El mapa agrupa las 171 pendientes. Agruparlas no demuestra su cierre.</aside></div></header>
<main>
<div class="flex tools"><form class="search" id="search"><input type="text" id="q" inputmode="numeric" maxlength="4" placeholder="ID de hoja · 0 a 292" aria-label="ID de hoja, de 0 a 292"><button>Buscar hoja</button></form>
<div class="wrap"><button class="pair" data-k="26">Ejemplo 97 + 117</button><button data-i="84">División 84</button><button data-i="246">División 246</button></div></div>
<div id="msg" role="status"></div>
<div class="layout"><section class="card"><div class="flex"><h2>Mapa de bloques</h2><span class="pill">64 bloques</span></div>
<div id="map" class="grid" aria-label="Elegir bloque"></div>
<div class="wrap muted">1 hoja <span class="legend i1"></span><span class="legend i2"></span><span class="legend i3"></span><span class="legend i4"></span><span class="legend i5"></span> 10 hojas completas</div>
<p class="footnote muted">El punto naranja identifica al ejemplo y a los cuatro bloques que reciben hojas divididas.</p>
<div class="line"><strong>169 hojas enteras + 2 divididas</strong><p class="muted">Hay 173 asignaciones. Cada división cubre los dos signos posibles de una variable adicional.</p></div>
</section>
<section class="card" id="detail" aria-live="polite"></section></div>
<footer><span>Datos integrados de bloques.csv, asignacion.csv y pendientes.csv</span><span>Consulta local · Sin conexión</span></footer></main>
<script>
"use strict";
const B=BLOCKS,L=LEAVES,$=x=>document.getElementById(x),sign=x=>x>0?"+"+x:"−"+(-x);
function lits(xs,main=xs){return xs.map(x=>'<span class="lit '+(!main.includes(x)?'other':x>0?'pos':'neg')+'">'+sign(x)+'</span>').join('')}
function chips(xs,i,part=false){return xs.map(x=>'<button class="id '+(part?'part ':x===i?'active':'')+'" data-i="'+x+'" aria-label="Ver hoja '+x+'">'+x+'</button>').join('')}
function render(k=26,i=null,jump=false){
 const [units,whole,part]=B[k],assigned=part.filter(x=>L[x][1].some(a=>a[0]===k)),other=part.filter(x=>!assigned.includes(x));
 $('q').value=i??'';$('msg').innerHTML='';
 $('map').innerHTML=Object.keys(B).map(Number).map(x=>{
   let n=B[x][1].length,c=n<3?n:n<5?3:n<8?4:5,t='Bloque '+x+' · '+n+' '+(n===1?'hoja completa':'hojas completas');
   return '<button data-k="'+x+'" title="'+t+'" aria-label="'+t+'" aria-pressed="'+(x===k)+'" class="i'+c+(x===k?' sel':'')+([9,11,26,37,61].includes(x)?' dot':'')+'">'+x+'</button>'
 }).join('');
 let h='<div class="flex"><h2>Bloque '+k+'</h2><div class="wrap"><button data-k="'+(k-1)+'" '+(k===1?'disabled':'')+' aria-label="Bloque anterior">←</button><button data-k="'+(k+1)+'" '+(k===64?'disabled':'')+' aria-label="Bloque siguiente">→</button></div></div>';
 if(i!==null){
  const [xs,rs]=L[i],branches=rs.map(([b,v])=>'<button class="'+(b===k?'chosen':'')+'" data-k="'+b+'" data-leaf="'+i+'">'+(v?sign(v):'Entera')+' → Bloque '+b+'</button>').join('');
  h+='<div class="route"><strong>Hoja '+i+' · '+(rs.length===2?'dos ramas':'asignación directa')+'</strong><p>'+(rs.length===2?'Elige un signo adicional para ver su bloque.':'La hoja contiene todos los literales de este bloque.')+'</p><div class="wrap">'+branches+'</div><span class="label">Literales de la hoja en orden original</span><div class="wrap">'+lits(xs,units)+'</div><p class="muted">En gris se muestran los literales ajenos al bloque seleccionado.</p></div>';
 }
 h+='<span class="label">Literales del bloque · '+units.length+'</span><div class="wrap">'+lits(units)+'</div><span class="label">Hojas completas · '+whole.length+'</span><div class="wrap">'+chips(whole,i)+'</div><span class="label">Hojas parciales · '+part.length+'</span>';
 h+=part.length?'<div class="wrap">'+chips(part,i,true)+'</div>':'<p class="muted">Ninguna hoja intersecta parcialmente este bloque.</p>';
 if(assigned.length)h+='<p class="footnote">Rama asignada de la hoja '+assigned[0]+' con el literal <strong>'+sign(L[assigned[0]][1].find(r=>r[0]===k)[1])+'</strong>.</p>';
 if(other.length)h+='<p class="muted footnote">Las '+(other.length===1?'intersecciones con la hoja ':'intersecciones con las hojas ')+other.join(', ')+' se asignan a otros bloques. Pulsa una hoja para ver su destino.</p>';
 if(k===26)h+='<div class="example"><strong>Una misma prueba para dos hojas</strong><p>La hoja 97 añade +1917 y la 117 añade −1917. Comparten los siete literales del bloque.</p><p>El certificado LRAT utiliza solo cinco de ellos.</p><div class="wrap">'+lits([-19,96,-28,5,-14])+'</div><p><b>7.094 pasos compartidos frente a 13.984 por separado</b></p><p>El verificador ejecutable aceptó la prueba conjunta. Aún falta comprobarla en el kernel de Lean. Ambas hojas siguen pendientes.</p></div>';
 else h+='<p class="muted line">Pulsa una hoja para ver su asignación. El bloque 26 tiene una prueba LRAT conjunta aún pendiente de verificación en el kernel de Lean.</p>';
 $('detail').innerHTML=h;
 if(jump&&matchMedia('(max-width:790px)').matches)$('detail').scrollIntoView();
}
function leaf(i){
 if(L[i])render(L[i][1][0][0],i,true);
 else $('msg').innerHTML='<div class="error">'+(Number.isInteger(i)&&i>=0&&i<=292?'La hoja '+i+' ya está cerrada y no figura entre las 171 pendientes.':'Introduce un ID entero entre 0 y 292.')+'</div>';
}
document.addEventListener('click',e=>{const t=e.target.closest('button');if(!t)return;const d=t.dataset;if(d.i)leaf(+d.i);else if(d.k)render(+d.k,d.leaf?+d.leaf:null,true)});
$('search').onsubmit=e=>{e.preventDefault();let s=$('q').value.trim();leaf(/^[0-9]{1,3}$/.test(s)?+s:NaN)};
render();
</script></html>'''
Path(sys.argv[1]).write_text(html.replace('BLOCKS',json.dumps(blocks,separators=(',',':'))).replace('LEAVES',json.dumps(leaves,separators=(',',':'))))

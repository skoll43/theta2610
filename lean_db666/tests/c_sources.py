#!/usr/bin/env python3
"""Build geometry certificates for a local refutation with a common cube.

The inputs are the original numbered clauses, the exported K13 tables, and
a prefix for the new Lean modules. The proof is checked by Lean independently
of the selection and of the Python transformations.
"""
import argparse
import re
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

import q_tri
import w_model
from rot1_lrat import check


def generate(rows, signals, groups, dest, prefix):
    check(re.fullmatch(r'[A-Z][A-Za-z0-9]*', prefix), 'bad module prefix')
    dest.mkdir(parents=True, exist_ok=True)
    count = sum(int(line.split()[0]) > 484781 for line in rows.read_text().splitlines())
    check(count > 0, 'no triangle cuts')
    model = w_model.generate(rows)
    with TemporaryDirectory() as temp:
        for script, extra in [('w_k', []), ('w_d', []), ('w_claw', [signals, groups])]:
            subprocess.run([sys.executable, '-B', Path(__file__).with_name(script+'.py'),
                            rows, *extra, temp], check=True)
        path = Path(temp)
        tri = q_tri.generate(q_tri.witnesses(rows, expected=count))
        tri = tri.replace('leaf 277', 'the shared proof').replace('Db666.ThetaT.LBatch.Q',
                                                                'Db666.ThetaT.LBatch.W')
        (path/'WTri.lean').write_text(tri.replace('quickGraphs', 'Q.quickGraphs'))
        (path/'WModel.lean').write_text(model.replace('exact from_sources', 'exact W.from_sources')
                                        .replace('  span_of_parts', '  W.span_of_parts'))
        for src in sorted(path.glob('W*.lean')):
            text = src.read_text().replace('Db666.ThetaT.LBatch.W', 'Db666.ThetaT.LBatch.' + prefix)
            text = re.sub(r'^import W(?!Source\b)', 'import ' + prefix, text, flags=re.M)
            (dest/(prefix + src.name[1:])).write_text(text)


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    for field in ('rows', 'signals', 'groups', 'dest'):
        ap.add_argument(field, type=Path)
    ap.add_argument('--prefix', default='C26')
    args = ap.parse_args()
    generate(**vars(args))

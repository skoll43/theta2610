#!/usr/bin/env python3
"""Check the executable-only trial on block 21. No kernel exclusion is claimed."""
import argparse
import csv
import gzip
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

from c_reuse import Catalogue
from rot1_lrat import TESTS, check


def pilot(combined):
    db = Catalogue(combined)
    block = db.blocks[21]
    proof = gzip.decompress((TESTS/'piloto-b21/block_21.lrat.gz').read_bytes())
    digest = sha256(proof).hexdigest()
    check(digest == '6f3546f114870e682a17c1fb28c52185f93b930369d56eedc2a270344dc839cf', 'LRAT digest')
    with TemporaryDirectory() as folder:
        db.verify(Path(folder), block, proof, 305113)
    n = db.n + len(block.lits)
    used = set()
    hints = 0
    for line in proof.splitlines():
        row = list(map(int, line.split()))
        cut = row.index(0)
        check(row[-1] == 0 and all(0 < x < row[0] for x in row[cut+1:-1]), 'expected RUP hints')
        hints += len(row) - cut - 2
        used.update(x for x in row[cut+1:-1] if x <= n)
    support = [lit for k, lit in enumerate(block.lits, db.n+1) if k in used]
    check(set(support) == {-19, -96, 5, 14, -15}, 'unexpected units')
    with (TESTS/'audit-26/pendientes.csv').open(newline='') as csvfile:
        leaves = sorted(int(r['hoja']) for r in csv.DictReader(csvfile)
                        if set(support) <= set(map(int, r['unidades'].split())))
    check(leaves == [104,123,173,174,175,201,202,222,223,278], 'unexpected leaf set')
    print('Unidades citadas', support)
    print('Hojas pendientes compatibles', leaves)
    print('Adiciones',305113,'pistas',hints,'bytes',len(proof))
    print('Filas base',sum(i <= db.n for i in used),'de ellas R-III',sum(445549 < i <= 484753 for i in used))
    print('Solo se ha verificado con el ejecutable LRAT.')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('combined', type=Path)
    pilot(ap.parse_args().combined)

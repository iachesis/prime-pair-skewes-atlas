"""Produce data only. Success of this generator is not Lean acceptance."""
from pathlib import Path
import csv
import sys


def generate(source, directory):
    rows = list(csv.DictReader(Path(source).open()))
    if [int(r['gap']) for r in rows] != list(range(10,1001,2)):
        raise ValueError('gap order or coverage')
    hits = []
    for row in rows:
        d, p, k = map(int, (row['gap'],row['cutoff'],row['count']))
        if row['status'] == 'open':
            continue
        if row['status'] != 'crossing' or not (0 < k <= p <= 10**13):
            raise ValueError(row)
        hits.append(f'  ({d}, ⟨{p}, {k}⟩)')
    Path(directory).mkdir(parents=True,exist_ok=True)
    body = ',\n'.join(hits)
    (Path(directory)/'Data.lean').write_text('''import Crossing.Engine

namespace Crossing
-- Inputs only. No verified status is attached to these rows.
def certificates : List (Nat × Certificate) := [
'''+body+''']
end Crossing
''')
    print('certificates written',len(hits))


if __name__ == '__main__':
    generate(*sys.argv[1:])

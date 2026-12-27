# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Assemble the 500-row atlas from the two immutable input tables."""
import csv
from fractions import Fraction
from hashlib import sha256
from io import StringIO
from pathlib import Path
from typing import NamedTuple

OEIS = 'Aiyash (https://oeis.org/A403210) and Ozeran (this atlas)'
EVIDENCE = Path(__file__).resolve().parents[1] / 'evidence'
RESULTS = EVIDENCE / 'results.csv'
KNOWN = EVIDENCE / 'known.csv'
# table_sound attaches only to the first digest. The other four rows have separate proofs.
CERTIFIED = 'c00ace4bd21265d45125f1e01d95b78dc03bf31c7349b5a9427c3d3604e50c0f'
EARLIER = 'a35f25d5f9b4f3b062bd16292a872a85af72ee1658dc592b3453e955b75c26b5'


class Row(NamedTuple):
    d: int
    p: int
    k: int
    source: str
    proof: str


def read_table(path=RESULTS, known=KNOWN):
    data, prior = path.read_bytes(), known.read_bytes()
    if sha256(data).hexdigest() != CERTIFIED:
        raise ValueError('input differs from the certified table')
    if sha256(prior).hexdigest() != EARLIER:
        raise ValueError('input differs from the four earlier results')
    header, *records = csv.reader(prior.decode('utf-8').splitlines())
    if tuple(header) != Row._fields:
        raise ValueError('unexpected columns for earlier results')
    rows = [Row(int(d), int(p), int(k), source, proof) for d, p, k, source, proof in records]
    for d, status, p, k in csv.reader(data.decode('ascii').splitlines()[1:]):
        if status != 'crossing':
            raise ValueError(f'incomplete result for {d}')
        source = OEIS if int(d) <= 126 else 'Ozeran (this atlas)'
        rows.append(Row(int(d), int(p), int(k), source, 'Crossing.table_sound'))
    if [row.d for row in rows] != list(range(2, 1001, 2)):
        raise ValueError('unexpected gap order or coverage')
    output = StringIO()
    writer = csv.writer(output, lineterminator='\n')
    writer.writerow(Row._fields)
    writer.writerows(rows)
    return output.getvalue().encode('utf-8'), rows


def write_atlas(out, data):
    dest = out / 'atlas.csv'
    if dest.is_symlink() or (dest.exists() and dest.stat().st_nlink != 1):
        raise ValueError(f'refusing to overwrite a link at {dest}')
    if not dest.exists() or dest.read_bytes() != data:
        dest.write_bytes(data)


def multiplier(d):
    """C_d / (2 C_tp), one factor per distinct odd prime divisor."""
    if d <= 0 or d % 2:
        raise ValueError('expected a positive even gap')
    value = Fraction(1)
    while d % 2 == 0:
        d //= 2
    r = 3
    while r <= d:
        if d % r == 0:
            value *= Fraction(r - 1, r - 2)
            while d % r == 0:
                d //= r
        r += 2
    return value


if __name__ == '__main__':
    data, _ = read_table()
    write_atlas(EVIDENCE, data)

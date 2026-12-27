"""Reconcile full numerical outputs. Any disagreement stops before writing data."""
import csv
from hashlib import sha256
from pathlib import Path
import sys
import tarfile

base = Path(__file__).resolve().parents[1]
scratch = base / "scratch"
evidence = base / "evidence"
gaps = range(10, 1001, 2)
limit = 10**10
predictions = {10: (5206417, 44636), 26: (6053, 164),
               56: (8150929151, 27320234), 84: (1996345459, 15308410)}


def paul():
    archive = scratch / "paul.tgz"
    if sha256(archive.read_bytes()).hexdigest() != (
            "b0fcdb36abfe5febcd831067d6eb535a72111ae11f796509f74bc764020ddf85"):
        raise ValueError("Paul archive identity")
    out = {}
    with tarfile.open(archive, 'r|gz') as f:
        for member in f:
            if member.name != "primary.csv" or not member.isfile():
                continue
            rows = f.extractfile(member)
            if next(rows).strip() != b'x,h,pi_h(x)':
                raise ValueError("schema")
            for line in rows:
                if line.startswith(b'Total CPU time:'):
                    break
                x, d, k = map(int, line.split(b','))
                if x <= limit and d in gaps:
                    if (d,x) in out:
                        raise ValueError("duplicate reference")
                    out[d,x] = k
            break
    levels = {x for _,x in out}
    present = {d for d,_ in out}
    if len(present) != 214 or len(levels) != 63 or set(out) != {(d,x) for d in present for x in levels}:
        raise ValueError("incomplete reference")
    return out


def read(path):
    rows, counts, ends = {}, {}, {}
    with path.open() as f:
        for kind, sd, sx, sk in csv.reader(f):
            d,x,k = map(int, (sd,sx,sk))
            if d not in gaps or not 0 < x <= limit or not 0 <= k <= x:
                raise ValueError((path,d,x,k))
            if kind == 'level' and (d,x) not in counts:
                counts[d,x] = k
            elif kind == 'limit' and x == limit and d not in ends:
                ends[d] = k
            elif kind in ('crossing','open') and d not in rows and (kind=='crossing' or x==limit):
                rows[d] = (kind,x,k)
            else:
                raise ValueError((path,kind,d,x,k))
    if rows.keys() != set(gaps):
        raise ValueError("missing gaps")
    return rows, counts, ends


def reconcile():
    ref = paul()
    a, counts, ends = read(evidence/'stream.csv')
    b, extra, more = read(evidence/'window.csv')
    grid = {(d,x) for d in gaps for x in {v for _,v in ref}}
    if extra or more or ends.keys() != set(gaps) or counts.keys() != grid:
        raise ValueError("missing level counts")
    for d in gaps:
        if a[d] != b[d]:
            raise ValueError((d, a[d], b[d]))
        if d in predictions and a[d] != ('crossing', *predictions[d]):
            raise ValueError((d,a[d],predictions[d]))
        if ends[d] != counts[d,limit] or (a[d][0]=='open' and ends[d]!=a[d][2]):
            raise ValueError((d,ends[d]))
    for key,v in ref.items():
        if v != counts.get(key):
            raise ValueError((key,v,counts.get(key)))
    with (evidence/'first-pass.csv').open('w') as f:
        print('gap,status,cutoff,count',file=f)
        for d in gaps:
            print(d,*a[d],sep=',',file=f)
    print('matched rows',len(a),'matched Paul levels by gap',len(ref),
          'predictions',len(predictions))
    print('open',*[d for d in gaps if a[d][0]=='open'])


if __name__ == '__main__':
    if sys.argv[1:] == ['levels']:
        print(*sorted({x for _,x in paul()}),sep='\n')
    elif not sys.argv[1:]:
        reconcile()
    else:
        raise SystemExit("usage: reconcile.py [levels]")

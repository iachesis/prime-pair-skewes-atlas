"""Reconcile the extension for the four open gaps against the first pass."""
import csv
from reconcile import evidence, gaps, limit


def results(path, remaining, bound, stream):
    with path.open() as f:
        rows = list(csv.reader(f))
    by_gap, checkpoints, ends = {}, {}, {}
    for kind,d,x,k in rows:
        d,x,k = int(d),int(x),int(k)
        if d not in remaining or not 0 <= k <= x <= bound:
            raise ValueError((kind,d,x,k))
        if kind in ('crossing','open') and d not in by_gap:
            by_gap[d] = (kind,x,k)
        elif stream and kind=='level' and x==limit and d not in checkpoints:
            checkpoints[d] = k
        elif stream and kind=='limit' and x==bound and d not in ends:
            ends[d] = k
        else:
            raise ValueError((kind,d,x,k))
    if stream and (checkpoints.keys()!=remaining or ends.keys()!=remaining):
        raise ValueError('missing checkpoints or totals')
    return by_gap, checkpoints, ends


def first_pass(f):
    rows = csv.reader(f)
    if next(rows, None) != ['gap','status','cutoff','count']:
        raise ValueError('header')
    table = {}
    for sd,kind,sx,sk in rows:
        d,x,k = int(sd),int(sx),int(sk)
        if d in table or not 0 <= k <= x <= limit:
            raise ValueError((d,x,k))
        if not ((kind=='open' and x==limit) or (kind=='crossing' and k>0)):
            raise ValueError((kind,d,x,k))
        table[d] = kind,x,k
    if list(table)!=list(gaps):
        raise ValueError('coverage')
    return table


def valid_increment(kind, x, k, previous):
    return limit < x and int(kind=='crossing') <= k-previous <= x-limit


def valid_total(kind, x, k, bound, total):
    # At most one event per lower member. Open rows own the full range.
    return 0 <= total-k <= bound-x and (kind!='open' or x==bound)


def merge(bound):
    with (evidence/'first-pass.csv').open() as f:
        table = first_pass(f)
    remaining = {d for d in gaps if table[d][0]=='open'}
    a,checkpoints,ends = results(evidence/'extended-stream.csv',remaining,bound,True)
    b,_,_ = results(evidence/'extended-window.csv',remaining,bound,False)
    if set(a)!=remaining or a!=b:
        raise ValueError((a,b))
    for d, (kind,x,k) in a.items():
        if table[d][2]!=checkpoints[d] or not valid_increment(kind,x,k,checkpoints[d]):
            raise ValueError((d,x,k))
        if not valid_total(kind,x,k,bound,ends[d]):
            raise ValueError('incomplete extension')
        table[d] = kind,x,k
    with (evidence/'results.csv').open('w') as f:
        print('gap,status,cutoff,count',file=f)
        for d in gaps:
            print(d,*table[d],sep=',',file=f)
    print('agreed extension',a)


if __name__ == '__main__':
    import sys
    merge(int(sys.argv[1]))

# /// script
# requires-python = ">=3.12"
# dependencies = ["numpy==2.5.5", "scipy==1.18.1"]
# ///
"""Reproduce the comparisons in the atlas without searching for crossings."""
import csv
from fractions import Fraction
from hashlib import sha256
from math import erfc, isqrt, sqrt
from pathlib import Path
from statistics import mean
import sys

import numpy as np
from scipy.stats import mannwhitneyu

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'audit'))
from atlas import multiplier, read_table
from reconcile import evidence, read

MODULI = (3, 5, 7, 11, 13)
LEVELS = (10**5, 10**6, 10**7)


def squares(q):
    return {a*a % q for a in range(1, q)}


def compare(d, residuals, q):
    """Nonresidues vs residues. Keep the pooled regression fixed."""
    qr = np.isin(d % q, list(squares(q)))
    nr = (d % q != 0) & ~qr
    a, b = residuals[qr], residuals[nr]
    if len(np.unique(residuals[qr | nr])) != len(a) + len(b):
        raise ValueError('exact rank test requires untied observations')
    u, prob = mannwhitneyu(b, a, alternative='two-sided', method='exact')
    print(f'{q:2}  {len(a):3} {len(b):3}  {np.exp(b.mean()-a.mean()):.8f}'
          f'  {int(u):5}  {prob:.10g}')
    if q == 5:
        m, n = len(a), len(b)
        z = (abs(u-m*n/2) - 0.5) / sqrt(m*n*(m+n+1)/12)
        print(f'Normal approximation with continuity correction: z={z:.9f}, p={erfc(z/sqrt(2)):.10g}')


def mean_test(d, residuals):
    """Sensitivity check, two-sided Monte Carlo label test on the log means."""
    values = residuals[d % 5 != 0]
    qr = np.isin(d[d % 5 != 0] % 5, [1, 4])
    n = int(qr.sum())
    delta = abs(values[qr].mean() - values[~qr].mean())
    rng = np.random.Generator(np.random.PCG64(20261227))
    hits = 0
    for _ in range(1000):
        batch = rng.permuted(np.broadcast_to(values, (1000, len(values))), axis=1)
        diff = batch[:, :n].mean(axis=1) - batch[:, n:].mean(axis=1)
        hits += np.count_nonzero(abs(diff) >= delta)
    print(f'Mean test: {hits} / 1000000, plus-one p = {(hits+1)/1000001:.9f}')


def prime_mask(limit):
    """Primality flags for marginal frequencies and fixed-cutoff counts only."""
    keep = np.ones(limit + 1, dtype=bool)
    keep[:2] = False
    for r in range(2, isqrt(limit) + 1):
        if keep[r]:
            keep[r*r::r] = False
    return keep


def excess(items, q):
    """Percent excess, quadratic residues over nonresidues. Exclude class zero."""
    qr = squares(q)
    a = mean(v for h, v in items.items() if h % q in qr)
    b = mean(v for h, v in items.items() if h % q and h % q not in qr)
    return 100 * (a / b - 1)


def five_components(n, model):
    """Separate the race between groups from the imbalance within each group."""
    scale = Fraction(4, sum(n))
    a, b, c, f = (scale * v for v in n[1:])
    eps, u, v = (b+c-a-f)/4, (a-f)/2, (b-c)/2
    correction = u*u + 4*u*v - v*v
    if 4*eps + correction != scale**2 * (model[1] - model[2]):
        raise ValueError('inconsistent modulo 5 decomposition')
    print(f'          5    epsilon {eps}, u {u}, v {v}, J {correction}')


def fixed_levels(rows):
    source = evidence / 'stream.csv'
    if sha256(source.read_bytes()).hexdigest() != (
            '5f3fafbad0e2b27efdfd514a2a2efb1a31c244590bbcad538868d2ae3fdb9f2e'):
        raise ValueError('changed fixed-level sample')
    _, levels, _ = read(source)
    with (evidence / 'six.csv').open() as file:
        saved_six = {int(x): int(k) for kind, d, x, k in csv.reader(file)
                     if kind == 'level' and d == '6'}
    small = [row.d for row in rows if row.d < 10]
    prime = prime_mask(max(LEVELS) + max(small))
    primes = np.flatnonzero(prime)
    print('x         q    model %    observed %    prime counts in classes 1,...,q-1')
    for x in LEVELS:
        # The lower prime may equal x. Its partner may lie as high as x+d.
        for d in small:
            levels[d, x] = int(np.count_nonzero(prime[:x+1] & prime[d:x+d+1]))
        if levels[6, x] != saved_six[x]:
            raise ValueError(f'different fixed-level count for gap 6 at {x}')
        print('Fixed cutoff', x, {d: levels[d, x] for d in small})
        # The common factor 2 C_tp L(x) cancels between groups.
        observed = {d: levels[d, x] / multiplier(d) for d, *_ in rows}
        for q in MODULI:
            n = np.bincount(primes[primes <= x] % q).tolist()
            n[0] = 0
            # The common normalization of the autocorrelations cancels too.
            model = {h: Fraction(sum(n[a]*n[(a+h) % q] for a in range(q)))
                     for h in range(1, q)}
            print(f'{x:8} {q:2}  {float(excess(model, q)):10.6f}'
                  f'  {float(excess(observed, q)):10.6f}    {n[1:]}')
            if q == 5:
                five_components(n, model)
                for group in ((1, 4), (2, 3)):
                    avg = mean(v for d, v in observed.items() if d % q in group)
                    print('Mean normalized count', group, float(avg))


def main():
    data, rows = read_table()
    if (evidence / 'atlas.csv').read_bytes() != data:
        raise ValueError('the saved atlas differs from the inputs')
    d = np.array([r.d for r in rows])
    p = np.array([r.p for r in rows])
    f = np.array([float(multiplier(r.d)) for r in rows])
    for mask in (d > 0, d % 3 == 0):
        print('Cumulative at 10^4 through 10^12:', [int((p[mask] <= 10**i).sum()) for i in range(4, 13)])
    design = np.column_stack([np.ones(len(d)), np.log(f), np.log(d)])
    beta = np.linalg.lstsq(design, np.log(p), rcond=None)[0]
    errors = np.log(p) - design @ beta
    print('Intercept, log F, log d:', beta, 'R²:', 1-errors.var()/np.log(p).var())
    for mask in (d % 3 == 0, d % 3 != 0):
        print('n, median p, geometric mean p:', mask.sum(), np.median(p[mask]),
              np.exp(np.log(p[mask]).mean()))
    terms = np.column_stack([np.log(p), design[:, 1:] * beta[1:], errors])
    print('Multiples of 3 minus others (log p, fitted F, fitted d, residual):',
          terms[d % 3 == 0].mean(axis=0) - terms[d % 3 != 0].mean(axis=0))
    print('Geometric mean ratio at 3:',
          np.exp(np.log(p[d % 3 == 0]).mean() - np.log(p[d % 3 != 0]).mean()))
    delta = terms[np.isin(d % 5, [2, 3])].mean(axis=0) - terms[np.isin(d % 5, [1, 4])].mean(axis=0)
    print('N minus R at 5 (log p, fitted F, fitted d, residual):', delta)
    print('Unadjusted ratio at 5:', np.exp(delta[0]), 'total log adjustment:', delta[1:3].sum())
    for label, sample in [('all', d > 0), ('lower', d <= 500), ('upper', d >= 502)]:
        print(label, '  R   N    ratio         U   rank p')
        for q in MODULI:
            compare(d[sample], errors[sample], q)
        mean_test(d[sample], errors[sample])
    fixed_levels(rows)


if __name__ == '__main__':
    main()

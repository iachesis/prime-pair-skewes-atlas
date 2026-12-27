"""Numerical audit B. Arb balls, a zeta product, and secants of the integral."""
import ctypes as ct
from functools import lru_cache
from math import isqrt
from pathlib import Path
from resource import getrusage, RUSAGE_SELF
import sys
from time import monotonic

from flint import arb, ctx

ctx.prec = 224
unit = 2**32
lib = ct.CDLL(str(Path(__file__).resolve().parents[1] / "scratch/window.so"))
U, P = ct.c_uint64, ct.c_void_p
lib.sieve.argtypes = [P, U, U, P, U]
lib.sieve.restype = None
lib.search.argtypes = [P, U, U, U, U, U, ct.POINTER(U)]
lib.search.restype = U


def primes(n):
    flags = bytearray([1]) * (n+1)
    for p in range(2, n+1):
        if flags[p]:
            yield p
            if p*p <= n:
                flags[p*p::p] = bytes((n-p*p)//p+1)


def twice_twin():
    # For p > 31 expand (1-2/p)/(1-1/p)^2 as a product over k.
    small = list(primes(31))
    a = arb(2)
    for p in small[1:]:
        a *= 1 - arb(1)/(p-1)**2
    exponents = {}
    for k in range(2, 30):
        v = 2**k-2-sum(i*b for i, b in exponents.items() if k % i == 0)
        if v < 0 or v % k:
            raise ArithmeticError(k)
        exponents[k] = v//k
        z = arb(k).zeta()
        for p in small:
            z *= 1-arb(1)/p**k
        a /= z**exponents[k]
    error = arb(4)*2**30/(29*31**29)
    return a * arb(0, error).exp()


@lru_cache(maxsize=65536)
def primitive(q):
    y = arb(q).log()
    return -1/y + y.log() + (y/2)*y.hypgeom([1, 1], [2, 3])


def integral(q):
    return primitive(q)-primitive(2)


def bottom(ball):
    return int((ball*unit).lower().floor().unique_fmpz())


def verify_segment(buf, lo, size, d, coeff, rank, left, right):
    pos = 0
    first = left * coeff
    last = right * coeff
    while pos < size:
        margin = max(0, bottom(first-rank.value))
        # The previous count is known safe by induction. A zero increment
        # is valid on the whole segment even on the first odd position.
        length = size-1-pos
        slope = max(0, bottom((last-first)/length)) if length else 0
        if margin+slope*length >= 2**64 or size >= 2**32:
            raise OverflowError((d, lo))
        i = lib.search(buf, size, d//2, pos, margin, slope, ct.byref(rank))
        if i == size:
            return None
        q = lo+2*i
        test = integral(q)*coeff
        if test < rank.value:
            return q, rank.value
        if not test >= rank.value:
            raise ArithmeticError(f"undecided d={d} q={q}")
        pos = i+1
        if pos < size:
            first = integral(q+2)*coeff
    return None


def run(limit, gaps):
    start = monotonic()
    if not (2 <= limit <= 10**13 and gaps and
            all(2 <= d <= 1000 and d%2 == 0 for d in gaps)):
        raise ValueError("invalid input")
    base = list(primes(isqrt(limit+1000)))[1:]
    table = (ct.c_uint32 * len(base))(*base)
    c = twice_twin()
    print("twice twin", c, file=sys.stderr)
    factors = {}
    for d in gaps:
        value = c
        for r in primes(d):
            if r>2 and d%r==0:
                value = value*(r-1)/(r-2)
        factors[d] = value
    ranks = {d: U(0) for d in gaps}
    buf = ct.create_string_buffer(2**21+500)
    lo = 3
    while lo <= limit and factors:
        size = min(2**21, max(64, lo//4), (limit-lo)//2+1)
        lib.sieve(buf, lo, size+500, table, len(base))
        left, right = integral(lo), integral(lo+2*(size-1))
        for d in list(factors):
            result = verify_segment(buf, lo, size, d, factors[d], ranks[d], left, right)
            if result:
                print("crossing", d, *result, sep=",", flush=True)
                del factors[d]
        lo += size*2
    for d in factors:
        print("open", d, limit, ranks[d].value, sep=",")
    print(f"seconds={monotonic()-start:.6f} peak_KiB={getrusage(RUSAGE_SELF).ru_maxrss}",
          file=sys.stderr)


if __name__ == "__main__":
    run(int(sys.argv[1]), list(map(int, sys.argv[2:])))

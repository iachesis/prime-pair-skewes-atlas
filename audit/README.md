# Independent finite calculations

Two programs search for the first crossing at each gap. They share no
sieve, interval, prime table or coefficient code. Run the commands from
the root of the package on 64-bit Linux.

## Reproduction

Use GCC 14.2, GMP 6.3, MPFR 4.2.2, primesieve 12.15, Python 3.12 and
python-flint 0.9.0 (FLINT 3.6). With the development packages installed
and a checked out copy of primesieve at
`4f85384851da23c36c01ec01ef85b5d9d246e556` in `scratch/primesieve` run

```sh
mkdir -p scratch/obj
(cd scratch/obj && g++ -std=c++20 -DNDEBUG -O3 -march=native \
  -I../primesieve/include -I../primesieve/src -c ../primesieve/src/*.cpp && \
  ar rcs libprimesieve.a *.o)
g++ -std=c++20 -O3 -march=native -Wall -Wextra -Iscratch/primesieve/include \
  audit/stream.cpp audit/mpfr/certify_li2_mpfr.cpp scratch/obj/libprimesieve.a \
  -lmpfr -lgmpxx -lgmp -o scratch/stream
gcc -O3 -march=native -Wall -Wextra -fPIC -shared audit/window.c -o scratch/window.so
python3 audit/controls.py
scratch/stream 349018493647 6 </dev/null
```

Both commands take an inclusive limit and one or more positive even gaps
from 2 through 1000. Use `scratch/stream LIMIT d ...` with sorted positive
sample levels on stdin (or /dev/null), and `python3 audit/window.py LIMIT d ...`.
A nonzero exit invalidates the run. The output fields are record type, d,
lower-member cutoff and inclusive count. An open row only excludes a crossing
through its stated cutoff. A crossing stops the search for its gap. Stream
continues counting to all requested sample levels and the final limit.

## Why the comparisons work

Only a pair event can start a positive discrepancy. The count is constant
between events and the estimate H increases. Its derivative C_d/log²(x)
decreases for x ≥ 2. Both algorithms count all prime pairs, even across
block boundaries, by retaining the extra upper members needed. Even lower
members cannot contribute because 2+d is composite.

**Stream.** The primesieve iterator supplies odd primes. Intersect each
packed word with the word shifted by d/2 odd positions, carrying bits across
word boundaries. The two dyadics enclosing C₆ in the gap-six computational
certificate, divided by two and multiplied by the exact odd-prime correction,
enclose C_d. The files in `mpfr/` are unchanged from the gap-six
package. This route relies on the gap-six
coefficient enclosure. MPFR with directed rounding at 128 bits computes
L(x) by subtracting the value at 2 of Ei(log x) − x/log x. Ei increases
at positive arguments. From an anchor a to block end b use the lower line
H(a) + H′(b)(x−a), rounding intercept and slope down in units of 2⁻⁴⁰.
The count at a group end can exclude the entire group using the line at
the group start. Otherwise inspect the set bits in order. Re-anchor when
needed and require strict separation from the upper bound to report a hit.
The allowed limit is 10¹³. Line slopes and values fit in 128 bits since
the checked integers are below 2¹¹⁰ and each step is at most 2²², with
the actual slope at b bounded by 100 × 2⁴⁰ (C_d ≤ 16 for d ≤ 1000,
by the at most four distinct odd prime divisors and their decreasing factors).

**Window.** A byte sieve crosses off odd multiples starting with the first
one at least both the left endpoint and r². Trial primes through the integer
square root of the largest possible upper member suffice. Intersect bytes
directly. Use Arb balls at 224 bits. With y = log x an antiderivative is

    −1/y + log y + (y/2) ₂F₂(1,1;2,3;y).

Expanding the last term gives ∑ yⁿ/(n(n+1)!) for n ≥ 1. Differentiating
with respect to y gives exp(y)/y² for the entire expression. Subtract the
value at 2. For each window, concavity puts the secant below H. Round
the starting surplus over the previous count and the secant slope down in
units of 2⁻³². Clipping either at zero is safe by monotonicity and the
previous sign. Require the whole integer line to fit in 64 bits and fewer
than 2³² positions. If a block fails the bound, check its pairs in order.
On the first inconclusive comparison evaluate H directly and resume at
the next odd position after a certified nonpositive sign.

The independent coefficient uses small primes through 31 and zeta values.
For z = 1/p, p > 31, factor (1−2z)/(1−z)² as ∏(1−zᵏ)^bₖ over k ≥ 2.
Log coefficients give ∑_{k|n} k bₖ = 2ⁿ−2. The integers bₖ count primitive
binary necklaces of length k, by partitioning nonconstant words by least
period, so 0 ≤ bₖ ≤ 2ᵏ. Remove primes through 31 from ζ(k) before raising
it to −bₖ. The omitted log magnitude from k ≥ 30 is bounded by
4·2³⁰/(29·31²⁹), since −log(1−u) ≤ 2u here, the geometric ratio is at
most 2/32, and ∑_{n>31} n⁻³⁰ ≤ 31⁻²⁹/29. Exponentiating this error ball
encloses the omitted factor. All series used here converge absolutely.

These are mathematical arguments for the two computations. Neither turns
a program output into an accepted Lean certificate.

## Table inputs

The first pass compares the counts with the raw data of D. Paul, linked
from the [replication package](https://github.com/davidjohnpaul/prime-differences-replicate/tree/4fb39730b4bfa6afd45dcc348f4804dc9c520018).
Save the [archive](https://turing.une.edu.au/~dpaul4/prime_differences/2026-05-08_raw_data.tgz)
as `scratch/paul.tgz`. The scripts check that it is the same file and read only
the counts. The first pass uses the two programs built above.

```sh
bash audit/run.sh
```

The reconciliation reads only the named primary CSV as a stream. It
requires both results for all 496 gaps and exact agreement on status,
cutoff and count. It checks four values computed beforehand and every applicable
sample in Paul’s data, including those beyond early crossings. Logs report elapsed
wall time and maximum resident size in KiB on Linux. Python timing starts
after imports, the C++ timer at program entry. Neither includes building
dependencies, downloading inputs or reconciling the files.

The first pass returned four open gaps. To reproduce the chosen extension

```sh
echo 10000000000 | scratch/stream 100000000000 340 414 760 954 > evidence/extended-stream.csv 2> evidence/extended-stream.log
python3 audit/window.py 100000000000 340 414 760 954 > evidence/extended-window.csv 2> evidence/extended-window.log
python3 audit/extend.py 100000000000
python3 audit/certificates.py evidence/results.csv Crossing
```

The last command writes the Lean input. For the Lean proof of these rows,
follow [REPRODUCE.md](../REPRODUCE.md). The numerical searches alone
prove no theorem about them.

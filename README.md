# Prime pairs at even gaps from 2 to 1000

For each even gap from 2 to 1000, the atlas gives the first prime at which
the count of prime pairs exceeds the Hardy–Littlewood estimate, and the
count there. It has **500 rows**. Gaps 2, 4, 6 and 8 were known from
earlier publications. The 59 values for gaps 10 to 126 are also in OEIS
sequence [A403210](https://oeis.org/A403210) by Matthew Aiyash. We found
them independently and prove them here in Lean. The other **437**, for
gaps 128 to 1000, are new, to the best of our knowledge.

This is version 2. Our literature search was made on 26 December 2026,
and A403210, submitted on 4 December, was approved later that day.
Version 1 did not cite it and called all 496 values from gap 10 on new.
The values and the proofs have not changed.

The [paper](paper/atlas.pdf) describes the results and the proofs. The
table is in [atlas.csv](evidence/atlas.csv).

## What counts as a crossing?

We count a pair `(p, p + d)` as soon as the cutoff `x` reaches the
smaller prime `p`. Other primes may lie between the two members.
Write `π_d(x)` for the count and `D_d(x)` for the discrepancy.

```text
C_d = 2 ∏(1 - 1/(q - 1)²) ∏(r - 1)/(r - 2),
      over primes q > 2 and over primes r > 2 dividing d,
Li₂(x) = ∫₂ˣ dt/(log t)²,
D_d(x) = π_d(x) - C_d Li₂(x).
```

The discrepancy is the count minus the estimate.
We seek the first cutoff at which this difference is strictly positive.
Between pairs the count stays fixed while the estimate grows, so a first
crossing can occur only when a pair enters the count. The proofs use
the estimate without assuming the Hardy–Littlewood conjecture. They
cover the gaps in the table and say nothing about other gaps.

## The table

Each row of [atlas.csv](evidence/atlas.csv) has five columns.

| Column | Meaning |
| --- | --- |
| `d` | the gap |
| `p` | the smaller prime of the first pair with a positive discrepancy |
| `k` | the number of pairs up to `p`, that pair included |
| `source` | where the value comes from |
| `proof` | the Lean theorem that covers the row |

The smallest `p` is 6,053, at gap 26. The largest is 349,018,493,647,
at gap 6. Among the 437 new values the largest is 87,381,199,643, at gap 954.

## The result in Lean

```lean
Crossing.table_sound :
  certificates.map Prod.fst = requiredGaps ∧
  ∀ row ∈ certificates,
    Gap6.FirstCrossingWithCount row.1 row.2.p row.2.count ∧
    Gap6.IsFirstRealCrossing row.1 row.2.p
```

The theorem covers the [496 rows for gaps 10 to 1000](Crossing/Data.lean). It proves that
the gaps are exactly 10, 12, …, 1000 and that, for each row, both members
of the pair are prime, the count is exact and no real cutoff from 2 up to
`p` gives a positive discrepancy.

`Crossing.controls_sound` proves the same for gaps 2, 4 and 8. The proof
for gap 6 is in a [separate package](https://github.com/iachesis/prime-pair-skewes-gap6)
and was not repeated here. Gap 8 also has its
[own package](https://github.com/iachesis/prime-pair-skewes-gap8).

## How the proof works

One [checker](Crossing.lean) serves every gap. It sieves the numbers in
blocks and counts the pairs. A lower bound on the estimate at one pair
covers later pairs until the count reaches it, and then a new bound is
computed. An upper bound settles the sign at the last pair. The four
longest rows, at gaps 340, 414, 760 and 954, are split into parts that
pass on the count.

## What the proof relies on

`Crossing.table_sound` uses `propext`, `Classical.choice` and `Quot.sound`.
It also depends on 31 calculations made with `native_decide`.
Each adds a named equality axiom, so the proof relies on Lean’s
compiler and native evaluator. The [axiom report](evidence/lean-axioms.txt)
lists the names.

## Independent numerical calculation

Two [separate searches](audit/README.md) found the same prime and the same
count for all 496 gaps from 10 to 1000. They use different sieves, different interval
libraries and different bounds. Their results supply the rows that Lean
then checks against its own definitions.

## Patterns across gaps

The paper compares gaps by their remainder modulo small primes.
[theory/check.py](theory/check.py) repeats those calculations. They are
statistical and are not part of the Lean proof.

## How to reproduce the result

See [REPRODUCE.md](REPRODUCE.md) for instructions.
The numerical searches and the full Lean proof were run on
26 December 2026.

## Author, citation and licences

Oleksandr Ozeran
([ORCID 0009-0007-6054-4228](https://orcid.org/0009-0007-6054-4228)).
See [CITATION.cff](CITATION.cff) for citation details.

The paper has DOI
[10.5281/zenodo.25694796](https://doi.org/10.5281/zenodo.25694796).
The papers on gaps six and eight have DOIs
[10.5281/zenodo.25645790](https://doi.org/10.5281/zenodo.25645790) and
[10.5281/zenodo.25645765](https://doi.org/10.5281/zenodo.25645765).

The original code is licensed under [BSD 3-Clause](LICENSE).
The paper, the data and the scientific documentation are licensed under
[CC BY 4.0](LICENSE-DATA). Lean and mathlib have their own licences.

The files in `Gap6/` come from the gap-six package. `RealCutoff.lean`
leaves out the theorem about gap six. The Euler product
argument in [C6Euler.lean](Gap6/C6Euler.lean) adapts three lemmas and a
proof from
[PrimeGapsLib](https://github.com/AxiomMath/PrimeGapsLib/blob/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsTheory/Arithmetic/EulerProducts.lean).
Copyright (c) 2026 Axiom Math. All rights reserved.
Axiom Math wrote the original argument and licensed it under
[Apache 2.0](LICENSE-PrimeGapsLib).

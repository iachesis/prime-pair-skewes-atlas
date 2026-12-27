# Reproduce the atlas

Run the commands from the directory containing this file. Use `uv` for
Python 3.12 or later and `elan` for Lean and Lake.
The file `lean-toolchain` selects Lean 4.33.1. The package uses mathlib
4.33.1 and the dependency versions in `lake-manifest.json`. There is
no need to run `lake update`.

## Check the saved results

These commands run no search and no Lean. The first joins the 496
rows for gaps 10 to 1000 to the four earlier ones and writes `evidence/atlas.csv`. The second
writes the Lean input `Crossing/Data.lean`. Both files should come out
unchanged. The third tests that malformed search results are rejected.

```sh
uv run --no-project python audit/atlas.py
uv run --no-project python audit/certificates.py evidence/results.csv Crossing
uv run --no-project python audit/test_import.py
```

The next command compares the 500 rows printed in the paper with the
table and the Lean inputs. It needs `pdftotext` from Poppler.

```sh
uv run --no-project python paper/verify.py
```

## Repeat the comparisons between gaps

```sh
uv run --script theory/check.py
```

This prints the fit, the ratios and the probabilities given in the paper,
and the comparison at the cutoffs 10⁵, 10⁶ and 10⁷. It takes the counts
for gaps from 10 on from `evidence/stream.csv` and counts the pairs for
gaps 2, 4, 6 and 8 itself.

## Check the Lean proof

For the full proof, start with an empty build directory. The first
command below removes any previous build of the project. The second
fetches compiled mathlib files.

```sh
rm -rf .lake/build
lake exe cache get
export LEAN_NUM_THREADS=1
lake build +Crossing.Controls +Crossing.Coverage +Crossing.Short
lake build +Replay.Tests
```

`Crossing.Controls` checks gaps 2, 4 and 8 and rejects nine wrong inputs.
`Crossing.Short` checks the 55 rows from gap 10 on with `p` up to 100,000.
`Replay.Tests` compares split and unsplit scans on small cases.

The remaining rows need many hours. Build them one target at a time in
this order. If a build stops, run the same target again. Lake keeps the
finished ones.

```sh
for part in Rows155 Rows255 Rows355 Rows425 Rows465 Rows480 Rows486 \
  Rows489 Rows490 Rows491 Rows492 Gap340Part1 Rows493 \
  Gap414Part1 Gap414Part2 Rows494 \
  Gap760Part1 Gap760Part2 Gap760Part3 Rows495 \
  Gap954Part1 Gap954Part2 Gap954Part3 Gap954Part4 Gap954Part5 Rows496
do
  lake build "+Replay.$part" || break
done
lake build +Crossing.Batch
```

The number in `Rows155` and the later names says how many rows are checked
so far. Each full part of a long row scans 2³⁴ positions. Together the
496 rows cover 277,042,936,004 positions.

To print the axioms, save these lines as `Axioms.lean` and run
`lake env lean Axioms.lean`.

```lean
import Crossing.Batch
#print axioms Crossing.controls_sound
#print axioms Crossing.table_sound
```

`Crossing.table_sound` should list `propext`, `Classical.choice`,
`Quot.sound` and 31 named equality axioms from native evaluation, as in
[evidence/lean-axioms.txt](evidence/lean-axioms.txt). Four belong to the
coefficient, twelve to groups of rows, eleven to the parts of long rows
and four to their last intervals.

The equality axioms require trust in Lean’s compiler and native
evaluator. The report lists them without independently checking
the calculations.

## Repeat the numerical searches

Use a disposable copy of the package, because the programs write to
`evidence/`. Follow the [numerical guide](audit/README.md).

## Build the paper

The paper needs pdfLaTeX and BibTeX. TeX Live 2023 was used.

```sh
cd paper
export SOURCE_DATE_EPOCH=1798329600 FORCE_SOURCE_DATE=1 TZ=UTC
pdflatex atlas.tex
bibtex atlas
pdflatex atlas.tex
pdflatex atlas.tex
```

## Reproduction dates

The numerical searches and the full Lean proof were run on
26 December 2026.

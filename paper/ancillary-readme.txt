When Does Touch Change the Decision to Replan?
Shaohua Sun
EPFL and The University of Hong Kong

Reproduction guide
==================

The manuscript uses pdfLaTeX with a standard TeX Live installation.
The figures are drawn in TikZ. The bibliography is inline. No external
figures, bibliography processor, shell escape, or source downloads are
required to compile the article. From the directory containing main.tex
run the following command three times to resolve cross-references.

    pdflatex -no-shell-escape -halt-on-error main.tex

Checking the mathematics
========================

In the directory containing this README, use Lean 4.19.0 and Python 3.9
or newer. The lean-toolchain file selects the toolchain when using elan.
If using the Lean binary directly, place its bin directory on PATH.
No Mathlib checkout, Lake project, external Python libraries, or network
access is needed once the toolchain and interpreter are installed.

    lean --version
    python3 verify.py
    python3 examples.py

Use normal Python mode with assertions enabled. The scripts locate their
own files. The reference outputs are verification.txt and examples.txt.
Lean's version line may differ by platform. The verification output includes
the SHA-256 hashes of the three source files as checked. Each Lean file is
self-contained and can also be checked directly.

    lean -DwarningAsError=true TactileLimits.lean
    lean -DwarningAsError=true Threshold.lean
    lean -DwarningAsError=true Intervals.lean

Scope of the Lean results
=========================

The verification script checks all 51 theorem declarations, including
supporting lemmas. Each declaration has a corresponding #print axioms
command. The script requires successful Lean checking with warnings treated
as errors and accepts only propext, Classical.choice and Quot.sound as
reported axioms. It also checks for common proof placeholders in the source.

TactileLimits.lean
    The namespaces Contact, Value, Alarm and Identification and the
    opening aliasing results cover the two-world error bound, contact
    trends and authority, information value, a two-bin obstruction and
    the limits of passive identification. The Value rows store already
    weighted utilities with any price already charged to the R branch.

Threshold.lean
    The namespace Threshold treats an ordered list of bin totals.
    Grouped treats each bin as a list of fine-cell margins. The main
    declarations are Threshold.minimum_regret, Threshold.inversion_bound,
    Grouped.decomposition and Grouped.zero_total_regret_iff. The ordering
    of the outer list and the grouping of equal scores are input data.

Intervals.lean
    A Cell carries a lower and an upper bound for one weighted margin.
    The two lists give the kept prefix and the replanned suffix.
    The file checks endpoint bounds, attainment at both ends, and one
    simultaneous lower witness. In applications only splits between
    score bins are used.

All three files share the outer namespace TactileLimits. The formal
payoffs and scalar contact examples use integers. To evaluate a rational
decision table, clear denominators by one positive scale factor.
The statements about real interpolation, outer robust optimization,
mixtures, isotonic projection, price integrals, sampling and noisy
packets use mathematical proofs in the paper.

Numerical examples
==================

examples.py uses exact rational arithmetic. It prints the figure data,
integrated losses and interval bounds for the constructed example.
It compares the following calculations.

  * 3,905 ordered tables of lengths one through five. The bin means
    take five possible values. The script compares direct suffix search
    and isotonic fitting at all knots and checks the areas.
  * 1,296 four-cell interval boxes with one tied score bin. The script
    checks deterministic extrema, then compares the derivative scan to
    enumeration of monotone probabilities on the breakpoint grid.
  * 1,080 combinations of trend, tolerance, correction bound, delay,
    error rate and query price. The script enumerates deterministic
    decisions on the three possible packet symbols.

These examples are constructed. The only external outcome counts in
the article are the published episode aggregates cited in Section 8.1.
No robot trajectories or private data are included.

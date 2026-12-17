# When Does Touch Change the Decision to Replan?

**Shaohua Sun** · EPFL and The University of Hong Kong

[Read the paper](paper/Tactile_Replanning.pdf) · [Main theorem in Lean](lean/Threshold.lean#L271-L298) · [Run the example](#run-the-example) · [LaTeX source](paper/main.tex) · [中文说明](README.zh-CN.md)

A robot is halfway through inserting a plug. Its tactile sensor reports a large prediction error. **Should the robot keep executing its current plan or ask its vision-language-action policy for a new one?**

The answer depends on how replanning changes the chance of success. This repository contains the paper, its Lean 4 proofs for finite models, and runnable examples. The analysis fixes one decision time and the two continuation protocols, including what the robot does while it waits for a new plan.

## Where the threshold loses 12 points

In the paper's five-cell example, A and B produce the same alarm score. Replanning raises the probability of success in A by 0.6 and lowers it in B by 0.4. The table uses **constructed probabilities**, with equal cell weights and no query cost.

![Full touch succeeds with probability 76%, the best score lookup reaches 68%, and the best threshold reaches 64%. A and B share score 1.](examples/five-cells.svg)

1. **Compression costs 8 percentage points.** A rule that sees only the score must treat A and B alike. Its best choice is to replan in both. The loss in B is 0.4 × 1/5.
2. **Ordering costs another 4 points.** A rule that replans above a threshold cannot select score 1 and skip score 2. Its best cut keeps both bins and replans at scores 3 and 4. It gives up the net benefit of score 1, which is (0.6 − 0.4) × 1/5.

The two losses suggest different experiments. If compression dominates, test a richer signal such as signed load history. If ordering dominates, test a different decision rule on the same score.

## Run the example

Run commands from the repository root. The project pins [Lean 4.19.0](lean-toolchain) and uses only its standard library. [Elan](https://github.com/leanprover/elan) can select that toolchain. The Python scripts require Python 3.9 or later and no third-party packages.

```sh
lake build
lake env lean --run lean/FiveCells.lean
```

[FiveCells.lean](lean/FiveCells.lean) turns the probabilities into integer margins with a common denominator of 50. It imports the definitions from the main proof and applies the general decomposition to this table.

```text
Weighted margins in units of 1/50: [[6, -4], [-6], [2], [8]]
Score totals: [2, -6, 2, 8]
Always keep:    44%
Always replan:  56%
Best threshold: 64%
Score lookup:   68%
Full touch:     76%
Compression loss: 8 percentage points
Ordering loss:    4 percentage points
```

## Read the main result

For a given query price, all gains are measured relative to always keeping the plan. Let $F$ be the best gain with the full tactile observation, $A$ the best gain using any mapping from score to action, $H$ the best gain from a threshold, and $G$ the gain of the deployed threshold.

$$
F-G = \underbrace{(F-A)}_{\text{compression}} + \underbrace{(A-H)}_{\text{ordering}} + \underbrace{(H-G)}_{\text{threshold selection}}.
$$

**Theorem 2** characterizes when a threshold can recover the full gain. Each score bin must admit a common optimal action. After ties are grouped, a lower score that favors replanning must never precede a higher score that favors keeping. **Corollary 3** separates the remaining loss from selecting a particular threshold. Tuning that threshold can reduce only the last term.

### From the paper to the proofs

All names below sit under the `TactileLimits` namespace. The links open the relevant statements in the source files.

| Paper | Question | Lean entry points |
|---|---|---|
| Proposition 1 | When does extra information have positive value? | [`Value.exact_value` and `strict_value_iff`](lean/TactileLimits.lean#L186-L215) |
| Theorem 2 | What is lost by merging ties and imposing an order? | [`Grouped.decomposition` and `zero_total_regret_iff`](lean/Threshold.lean#L271-L298) |
| Theorem 2 | How much does an inverted pair cost? | [`Threshold.minimum_regret` and `inversion_bound`](lean/Threshold.lean#L87-L146) |
| Theorem 4 | Which interval endpoints attain the bounds? | [`Intervals.fixed_cut_bounds` and `common_minimizer`](lean/Intervals.lean#L86-L116) |
| Lemma 9 | Can randomization resolve indistinguishable states? | [`weighted_randomized_error`](lean/TactileLimits.lean#L19-L56) |
| Section 7.1 | When do two readings or a bounded correction suffice? | [`Contact.two_samples` and `bounded_correction_iff`](lean/TactileLimits.lean#L72-L120) |
| Section 7.3 | Can identical demonstrations require opposite actions? | [`Identification.same_log` and `no_passive_learner`](lean/TactileLimits.lean#L291-L328) |

**Scope of verification.** The three proof files contain 51 audited declarations, including supporting lemmas. Lean checks integer payoffs, finite seed lists, interval witnesses, and contact counterexamples. The paper gives the arguments for real intervals, robust mixtures, price integrals, statistical guarantees, and noisy packets. Section 8.2 describes how to test the assumptions on a robot.

## Reproduce the checks

```sh
python3 lean/verify.py
python3 examples/examples.py
```

The two scripts run independently. With only Python installed, start with the second command. Run without `-O` so assertions remain enabled.

| Check | Expected result | Reference output |
|---|---:|---|
| [Lean audit](lean/verify.py) | 51 declarations across 3 files | [Proof dependencies and hashes](results/verification.txt) |
| [Exact arithmetic](examples/examples.py) | 3,905 ordered tables · 1,296 interval boxes · 1,080 sensor and control settings | [Numerical results](results/examples.txt) |

The audit runs Lean with warnings treated as errors and checks every `#print axioms` report against `propext`, `Classical.choice`, and `Quot.sound`. The numerical checks use exact fractions. These counts refer to mathematical checks. The example uses no new robot data.

## Build the paper

The checked-in [PDF](paper/Tactile_Replanning.pdf) is ready to read. The [source](paper/main.tex) includes both TikZ figures and the bibliography. With Make installed, use the following targets from the repository root.

| Command | Result |
|---|---|
| `make check` | Run the Lean audit, Python checks, and five-cell demo. |
| `make paper` | Use pdfLaTeX from TeX Live to compile `build/main.pdf` in three passes. |
| `make arxiv` | Rerun both verification scripts and package the manuscript, proofs, and logs as `build/Tactile_Replanning_arXiv.zip`. |

## Citation

```bibtex
@unpublished{sun2026tactile,
  author = {Sun, Shaohua},
  title  = {When Does Touch Change the Decision to Replan?},
  year   = {2026},
  note   = {Research manuscript}
}
```

[Machine-readable citation](CITATION.cff) · [中文说明](README.zh-CN.md)

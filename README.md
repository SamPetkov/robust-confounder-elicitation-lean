# Lean 4 formalization and scripts for robust confounder selection under imperfect primary-set elicitation

[Hexagon 2612.01047v1](https://hexagonmath.org/2612.01047v1) · [Single-column PDF](reading-edition/main.pdf) · [LaTeX source](reading-edition/main.tex)

Companion repository for the preprint *Robust Confounder Selection Under Imperfect Primary-Set
Elicitation: Sharp Thresholds and Adaptive Query Complexity* (Samuil Petkov).

<!-- mathematical-illustration -->
## How often can a causal expert be wrong before repetition stops helping?

Suppose you want to measure the effect of $X$ on $Y$ and can observe only those two variables. If the sole arrow is $X \to Y$, you can adjust for nothing. Add a hidden common cause $U$ and **no adjustment using the observed variables works**. How reliably can you tell those answers apart if an expert sometimes gives the wrong one?

The paper revises Guo and Zhao’s rules for asking which variables block unwanted paths. Fix the number of observed variables and assume $Y$ is not an ancestor of $X$. If the chance of a wrong reply is at most $\varepsilon < 1/2$ after any sequence of earlier replies, a finite number of queries can drive the failure probability arbitrarily low. At 50%, even beating a coin flip can be impossible. The paper gives upper and lower bounds on the number of queries.

![Two causal graphs need different answers. Majority errors for one, five and twenty-one replies meet at a 50% reply error rate.](docs/intuition/motion.gif)

The curves give exact majority error probabilities for independent binary flips in the two-variable example, a special case of the paper’s history-dependent noise model.

[Reproduce the animation](docs/intuition/make_motion.py)
<!-- /mathematical-illustration -->

## Contents

| File | What it is |
|---|---|
| `Proof.lean` | Self-contained Lean 4 formalization (9,795 lines). SHA-256 `5b57b1a8c87c4b6ca3f37620fbeb5f80bd099e79c5ecd5142a9c41fe809f8f01`, as cited in the paper. |
| `CheckAxioms.lean` | Prints the axioms used by the main theorem. |
| `scripts/scout.py`, `scripts/explore.py`, `scripts/verify_ce.py`, `scripts/hunt_ce.py`, `scripts/hunt_ce_info.py`, `scripts/hunt_ce_deep.py`, `scripts/hunt_ce_admg4.py` | Python scripts for exploration and counterexample search described in Section 7.2 of the paper, and the computational check cited in Remark 6.7 (`verify_ce.py`). Not formally verified. |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | Lean 4.27.0 with Mathlib `v4.27.0` (commit `a3a10db0e9d66acbebf76c5e6a135066525ac900`). |

## Main theorem

`SolveAll.RobustConfounderSelectionElicitation` states Theorem 1.2 of the paper (nine clauses). For
`n ≥ 2` observed variables, arbitrary finite latent variables, causal DAGs in which `Y` is not an
ancestor of `X`, and both single-set and family-valued repaired primary-set oracles, it proves: the
finite-budget thresholds for the mis-elicitation model (i) and the bounded set-error models (ii-det)
and (ii-prob); the constructive upper budget and the adaptive TV and KL lower bounds; the barriers
for `ε ≥ 1/2` and `δ ≥ 1` and the `n = 2` split; the 0-query guessing boundary; and Propositions 6.1–6.6
(the budget inequality of Proposition 6.3 and parts of Proposition 6.4 are separate theorems in the
same file; for Propositions 6.4–6.6 only the graph-level facts are formalized).

Scope of the formalization:

- Valid adjustment sets are defined by the graphical generalized adjustment criterion. Its
  equivalence with the distributional adjustment formula is a cited theorem and is not formalized.
- Correctness is the soundness-and-completeness event of the paper, not the literal biconditional
  of the SolveAll statement.
- The consequences of Propositions 6.4–6.6 for Algorithm 1 of Guo and Zhao, the literal-criterion
  remarks in Theorems 4.2 and 4.4, Remarks 1.1, 1.3 and 6.7, and the Python scripts are not
  formalized.

The file imports only basic Mathlib modules (finite sets and types, the real numbers, floor,
relations, and tactics) and defines its own real exponential and logarithm (`rexp`, `rlog`) instead
of importing Mathlib's analysis library.

## Checking

```
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

Expected axiom output: `[propext, Classical.choice, Quot.sound]`. The file contains no `sorry`,
`admit`, `axiom`, `native_decide`, `implemented_by` or `extern`.

`lakefile.toml` keeps Lean's default `autoImplicit` setting: `Proof.lean` uses one auto-bound
implicit variable (`n`, near line 4900), so the build fails with `autoImplicit = false`.

This repository is not registered on the Palomar registry.

## AI use

The formalization, scripts and paper were produced by Google Gemini 4 Neon (via Google Antigravity
agents) working under the author's direction; Anthropic Claude (Claude Opus 5.5) was used for
read-only audits and for applying the resulting corrections. See the AI-use statement in the paper.

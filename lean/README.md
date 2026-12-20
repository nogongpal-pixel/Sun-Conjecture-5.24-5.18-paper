# Lean proofs of Sun’s Conjectures 5.18 and 5.24

| Conjecture | Guide and verification commands | Statements | Proof |
| --- | --- | --- | --- |
| 5.18 · manuscript proof | [Sections 2–7](Manuscript/README.md) | [AuditManuscript.lean](AuditManuscript.lean) | [Manuscript.lean](Manuscript.lean) |
| 5.18 · alternative proof | [Shifted Almkvist–Guillera series](Sun518/README.md) | [Audit518.lean](Audit518.lean) | [Sun518.lean](Sun518.lean) |
| 5.24 | [Ramanujan-type series](#conjecture-524) | [Audit.lean](Audit.lean) | [Sun524.lean](Sun524.lean) |

All targets use Lean 4.24.0. Run `lake build` here to build all three. For the manuscript proof of 5.18, run these commands after installing the dependencies as described in the [guide](Manuscript/README.md).

```sh
lake build Manuscript
lake env lean AuditManuscript.lean
lake env lean --run ReplayManuscript.lean
```

## Conjecture 5.24

[Read the five statements](Audit.lean) · [Main theorems](Sun524.lean) · [Definitions](Sun524/Defs.lean) · [Manuscript](../paper/main.tex)

The target is [Sun, Conjecture 5.24, equations (5.37)–(5.38)](https://arxiv.org/pdf/2603.29973v3#page=23). The formalization uses the gamma quotient in the manuscript. For each order $j$, `HasSum` gives convergence to the specified value, with the sum indexed by all natural numbers starting at zero.

| $j$ | $\sum_{n\geq 0}g^{(j)}(n)$ |
| --- | --- |
| 1 | $0$ |
| 2 | $-12$ |
| 3 | $0$ |
| 4 | $192\pi^2$ |
| 5 | $-30240\zeta(3)$ |

`Sun524.sun_conjecture_5_24` has no hypotheses. `Sun524.zeta3_eq` identifies the shifted cubic series with Mathlib's `riemannZeta 3`. The type of `checked_statement` in [Audit.lean](Audit.lean) spells out the actual gamma quotient and uses Mathlib's zeta function directly.

### Reproduce the verification

Install [elan](https://github.com/leanprover/elan), then run the following from the repository root. The toolchain file pins Lean 4.24.0. The manifest pins Mathlib and its dependencies.

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean
```

If the default Mathlib cache is inaccessible, its alternate mirror can be selected with `USE_FRO_CACHE=1 lake exe cache get`. On a memory-limited Linux machine use `LEAN_NUM_THREADS=2 lake build`.

[Audit.lean](Audit.lean) checks the restated theorem and prints the axioms used by the main results. The expected set for each is `propext`, `Classical.choice` and `Quot.sound`. There are no project axioms or admitted proofs.

[Replay.lean](Replay.lean) is an additional check. It imports the external dependencies into a fresh environment, rejects any new project axiom and submits the logical declarations of the project to Lean's kernel again. Lean's compiler also emits implementation helpers for recursive functions. The script reports and skips these helpers while checking the logical definitions themselves.

The verification run on Linux rebuilt all 77 proof modules from source using cached Mathlib dependencies. Both builds returned the same axiom lists. Kernel replay checked 1,071 distinct declarations. The two skipped compiler helpers were generated for the recursions defining the complex product `Wc` and the Legendre polynomials `leg`.

### Following the proof

The central argument in [Conclusion.lean](Sun524/Conclusion.lean) separates the limiting row, the bilateral evaluation and a regularized moment identity. [Sun524.lean](Sun524.lean) supplies all three proofs. The intermediate implications are useful places to inspect the dependence on each analytic calculation.

| Manuscript | Lean entry points | What is checked |
| --- | --- | --- |
| Section 1 | [Analytic](Sun524/Analytic.lean), [Bound](Sun524/Bound.lean), [Termwise](Sun524/Termwise.lean) | Holomorphy near zero, absolute convergence and termwise differentiation of every order |
| Section 2 | [Pair](Sun524/Pair.lean), [PochLimit](Sun524/PochLimit.lean), [Reflection](Sun524/Reflection.lean), [Upper](Sun524/Upper.lean) | The WZ identity for the full summands, the lattice denominators and both boundaries |
| Section 3 | [Row](Sun524/Row.lean), [RowIntegral](Sun524/RowIntegral.lean), [Transformation](Sun524/Transformation.lean) | Gaussian limit of the rescaled rows and the two successive telescopes |
| Section 4 | [JDisc](Sun524/JDisc.lean), [InitialDeriv](Sun524/InitialDeriv.lean), [Correction](Sun524/Correction.lean) | The initial-row derivative and the correction $84\zeta(3)t^5+O(t^6)$ |
| Section 5 | [Guillera](Sun524/Guillera.lean), [Evaluation](Sun524/Evaluation.lean), [Uniqueness](Sun524/Uniqueness.lean) | The comparison series, the two halves of the bilateral sum and its cosine evaluation near zero |
| Section 6 | [Moments](Sun524/Moments.lean), [Density](Sun524/Density.lean), [Sine](Sun524/Sine.lean), [RegSum](Sun524/RegSum.lean) | Regularized Legendre moments and the finite part after subtracting the pole |
| Section 7 | [Combine](Sun524/Combine.lean), [Taylor](Sun524/Taylor.lean), [ComplexExpansion](Sun524/ComplexExpansion.lean) | The five derivative values and the full complex remainder bound |

### Scope and proof choices

The formalization proves the main theorem and the five sums. It follows the mathematical structure of the paper with some changes to the intermediate arguments.

* The row limit uses step functions on the real line and dominated convergence. This lets the proof handle the translated mesh directly.
* The bilateral identity is proved for positive real shifts sufficiently close to zero, which is the range used in the expansion. Uniqueness uses periodic exponential decay and Liouville's theorem.
* The Legendre calculation stays in the angle variable. Polynomial approximation determines the continuous difference from its moments. The final integral uses a finite trigonometric sum and the Riemann–Lebesgue lemma.
* A right-hand expansion suffices for identifying derivatives. Analytic factorization then gives the complex $O(z^6)$ bound in `Sun524.main_expansion`.

OpenAI Codex produced this Lean formalization. The PDF, LaTeX source and source archive in `paper/` are the original release artifacts. Their verification note describes the state at that release. A Lean check does not establish priority or replace review of how the statement corresponds to the published conjecture.

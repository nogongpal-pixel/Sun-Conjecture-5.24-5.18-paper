# Sun 5.18 in Lean 4 · The manuscript proof

[Paper](../../paper518/Sun518.pdf) · [LaTeX](../../paper518/main.tex) · [Statements](../AuditManuscript.lean) · [Final proof](../Manuscript.lean) · [Kernel replay](../ReplayManuscript.lean)

The target is [Sun, Conjecture 5.18, equations (5.25)–(5.26)](https://arxiv.org/pdf/2603.29973v3#page=21). For

$$
g(x)=(532x^2+126x+9)\frac{\Gamma(6x+1)}{10^{6x}\Gamma(x+1)^6},
$$

`Sun518.MS.sun_conjecture_5_18` proves all five sums, indexed from zero, with no hypotheses. In increasing derivative order they are

$$
0,\qquad -250,\qquad 0,\qquad 15000\pi^2,\qquad -6510000\zeta(3).
$$

The [statement check](../AuditManuscript.lean) writes out the gamma quotient and uses Mathlib's `riemannZeta`. It also states the analytic expansion for complex shifts through degree five, with an $O(z^6)$ remainder, and the harmonic-number corollary. [Absolute convergence](../Sun518/Analytic.lean) holds for every derivative order.

## Reproduce the checks

Install [elan](https://github.com/leanprover/elan). The project pins Lean and Mathlib to 4.24.0.

```sh
git clone --single-branch --branch lean/sun518-manuscript https://github.com/nogongpal-pixel/Sun-Conjecture-5.24-5.18-paper.git
cd Sun-Conjecture-5.24-5.18-paper/lean
lake exe cache get
lake build Manuscript
lake env lean AuditManuscript.lean
lake env lean --run ReplayManuscript.lean
```

On a machine with limited memory, use `LEAN_NUM_THREADS=2 lake build Manuscript`. The audit should list only `propext`, `Classical.choice` and `Quot.sound`.

The replay script checks which theorems the final proof depends on, including the proofs of intermediate results. It requires the branch transformations, the Taylor coefficient argument, the Mellin calculation and the other steps in `checkRoute`. It rejects imports of the earlier proof's main module, rectangle, interpolation and Gram determinant modules. It then rechecks project declarations in a fresh kernel environment containing their external dependencies. The compiler-generated `coeff._unsafe_rec` helper is skipped. The recursive mathematical definition `coeff` is checked.

The verification run rebuilt the local proof modules from source with cached external dependencies. All 39 required dependencies occurred in the final proof. The kernel replay checked 1,645 declarations from 110 local modules, including shared results. No project axioms or admitted proofs were used.

## From the paper to Lean

The names below are in `Sun518.MS` unless linked to a shared module under `Sun518`. Start with [the final assembly](../Manuscript.lean). Its reduction combines the two integral estimates, the boundary evaluation and the Mellin integral.

| Paper equations | Main statements and proof files |
| --- | --- |
| (2.1)–(2.6) · Shift and beta integral | [Termwise differentiation](../Sun518/Termwise.lean), [beta integral](../Sun518/Beta.lean), [`radial_U`](RadialU.lean), [`F_op`](Shift.lean) and [`green`](PullGreen.lean). |
| (3.1)–(3.5) · Change of variables | [Geometry](../Sun518/Geometry.lean), [`pull_op` and `pullback`](Pullback.lean), [`R_pair` and `pull_pair_deriv`](PullPair.lean). [`R_green`](GreenR.lean) extends the derivative formula through $h=512$. |
| (4.1)–(4.5) · Triangle | [Diagonal polynomial](../Sun518/Certificates.lean), [two telescoping sums](Telescope.lean), [energy bounds](EnergyBound.lean), [limit at infinity](Energy.lean) and [`energy_deriv`](EnergyDeriv.lean). [`tail_bound`](Tail.lean) gives $O_t(h^{-1-3t})$. [`triangle_identity`](TriangleIntegral.lean) states the improper integral equality for every $t>0$. |
| (5.1)–(5.3) · Homogeneous solutions | [Gauss equation](Gauss.lean), [products](PullPhi.lean), [logarithmic constant](GINormalize.lean), [Euler derivative estimates](AsymJet.lean) and [`pair_phi`](PairLimit.lean). Green's identity and the limit at zero determine the pairing matrix. |
| (5.4)–(5.5) · The two branches | [`upper_from_limit`](UpperODE.lean) uses the third-order equation. [Continuation](BranchCont.lean) across the turning point uses a signed square root. [`phi_lower` and `phi_upper`](Branches.lean) give both transformations, including the common endpoint. |
| (6.1)–(6.4) · Boundary | [`match_pair`](Match.lean), [matching the first three components](Matching.lean), [`edge_value`](EdgeValue.lean), [`boundary_expansion`](LogBoundary.lean). The errors in the three coordinates contribute quadratically after linearization. |
| (6.5) · Taylor coefficients | [Euler derivatives](EulerUniform.lean), [`tc_hom`](CoeffHom.lean), [`tc_asym`](TaylorAsym.lean) and [uniqueness](HomBasis.lean) give [`tc_eq_phi` and `fixed_local`](Identify.lean). This comparison uses the differential equation and small-$q$ behavior independently of the boundary evaluation. |
| (6.6)–(6.7) · Uniform estimates | [Cauchy estimates](Cauchy.lean), [regularized series](UniformGeom.lean), [`uniform_first` and `uniform_second`](Uniform.lean), and the [endpoint correction](LogCorrection.lean). The reversed integral contributes $+8t^2/3+O(t^6)$. |
| (7.1)–(7.2) · Mellin transform | [Upper endpoint](MellinUpper.lean), [recurrence](MellinGreen.lean), [large-$t$ error](MellinAsymptotic.lean), [small-$t$ limit](LogDelta.lean) and [`mellin`](MellinFinal.lean). Periodicity and the limits give $I(t)=1/(2\pi^2t^3a(t))$ for every $t>0$. |
| (7.3), (1.2)–(1.3) · Conclusion | [Split at 512](IntegralSplit.lean), [reduction](LogReduction.lean), [full series for $\log J$](LogJ.lean) and [coefficient extraction](Extract.lean). The shared [complex extension](../Sun518/ComplexExpansion.lean) and [harmonic identity](../Sun518/Harmonic.lean) apply to this expansion. |

## Scope and formal choices

* The formal statements express the mathematics of the paper. The correspondence between those statements and the prose remains a matter for review. The archived PDF and LaTeX predate the Lean proofs.
* The beta integral uses the symmetric beta function and an affine substitution. The pullback acts directly on the four values $f,\theta f,\theta^2 f,\theta^3 f$. Finite triangles retain the top boundary until the derivative limit is justified locally uniformly.
* For the continuation formula cited in Section 5, [the required special case](Digamma.lean) is proved in Lean. A [Wronskian](Wronskian.lean) and an auxiliary [moment of the Gauss function](GaussMellin.lean) determine the normalization, using [the digamma identity](Psi.lean). This calculation is independent of the branch transformations. The Section 7 Mellin integral concerns a different function, $\Delta=Z^2-G^2$.
* In Section 6 the coefficients for real shifts are obtained from real parts of Cauchy coefficients. The second uniform estimate first subtracts $e^{2zL(p)}$, uses a bound proportional to $p^{3/4}$ on the open disk and lets the Cauchy radius increase to $1/8$. This gives the stated $O(t^3\sqrt p)$ error.
* The [earlier proof](../Sun518/README.md) remains available. Both use the same series, elementary identities and final implication from a Taylor expansion to derivative sums. Each derives the expansion separately.

OpenAI Codex produced the argument, manuscript and Lean formalization. Independent human review is pending. This repository makes no claim of priority.

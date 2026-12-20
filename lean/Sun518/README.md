# A Lean proof of Sun’s Conjecture 5.18

[Statements in Mathlib notation](../Audit518.lean) · [Theorems](../Sun518.lean) · [Definitions](Defs.lean) · [Paper](../../paper518/Sun518.pdf)

For $g(x)=(532x^2+126x+9)\Gamma(6x+1)/(10^{6x}\Gamma(x+1)^6)$, the proof evaluates the five sums in [Sun, Conjecture 5.18, (5.25)–(5.26)](https://arxiv.org/pdf/2603.29973v3#page=21).

$$
\left(\sum_{n=0}^{\infty}g^{(j)}(n)\right)_{j=1}^5
=\left(0,-250,0,15000\pi^2,-6510000\zeta(3)\right).
$$

The following results have no mathematical hypotheses. The names belong to the `Sun518` namespace.

| Theorem | Meaning |
| --- | --- |
| `sun_conjecture_5_18` | All five identities with `HasSum`, including convergence |
| `absolute_convergence`, `sum_derivatives` | Absolute convergence and differentiation through the series at zero for every natural order |
| `main_expansion` | Holomorphy at zero and a sixth-order remainder for complex shifts |
| `zeta3_eq`, `fifth_sum` | Identification of the cubic series with Mathlib’s Riemann zeta function and the resulting fifth sum |
| `harmonic_identity` | The paper’s harmonic-number corollary, Sun’s Conjecture 60(i) |

OpenAI Codex produced the formalization. It proves the main theorem and corollary by an alternative argument. In particular, the claims about analytic continuation and the Mellin transform in Sections 5–7 of the [manuscript](../../paper518/main.tex) are outside this verification. The PDF preserves the text written before this Lean proof. Human review and priority are separate questions.

## Reproduce the checks

With [elan](https://github.com/leanprover/elan) installed, run the following in a new directory.

```sh
git clone --branch lean/sun518 --single-branch https://github.com/nogongpal-pixel/Sun-Conjecture-5.24-5.18-paper.git
cd Sun-Conjecture-5.24-5.18-paper/lean
lake exe cache get
lake build Sun518
lake env lean Audit518.lean
lake env lean --run Replay518.lean
```

The [toolchain](../lean-toolchain) pins Lean 4.24.0. The [manifest](../lake-manifest.json) pins Mathlib and its dependencies. The local modules used for real Stirling estimates are shared with the 5.24 project. The proof of 5.24 itself is not a premise.

[Audit518.lean](../Audit518.lean) states the five derivative sums, complex expansion and harmonic-number identity using Mathlib definitions directly. Check the three statements against the paper, then inspect the dependencies printed by `#print axioms`. Only `propext`, `Classical.choice` and `Quot.sound` are expected. [Replay518.lean](../Replay518.lean) starts with the external dependencies and replays the locally imported mathematical declarations in the Lean kernel. It rejects new axioms and skips compiler-generated recursive implementations. The run for this proof checked 941 declarations in 58 local modules, including six shared with the 5.24 project. The only skipped implementation was generated for the recurrence `upper` in [CoeffBound](CoeffBound.lean).

## How the proof works

### 1. Translate and truncate

Let $S(t)=\sum_{n\ge0}g(n+t)$. [Bound](Bound.lean), [Termwise](Termwise.lean) and [Analytic](Analytic.lean) justify the local holomorphic sum. Use the paper’s $a$, $J$, $L$, $r$, $p$ and $M$, and set

$$
w_n(t,q)=\frac{a(n+t)}{J(t)}q^{n+t},\qquad
m_j(t)=\sum_{n\ge0}w_n(t,u)(n+t)^j,\qquad u=\frac{27}{125}.
$$

At $h=64$ the two arguments agree at $u$. Write $m(t)=(m_0(t),m_1(t),m_2(t))$ and $E(s,t)=E(m(s),m(t))$, where $E$ denotes the symmetric bilinear form `edgeForm` in [MomentDefs](MomentDefs.lean). [Beta](Beta.lean) and [Measure](Measure.lean) evaluate each diagonal integral. [Certificates](Certificates.lean), [Cell](Cell.lean), [Triangle](Triangle.lean) and [Rectangle](Rectangle.lean) establish the differential identities at finite truncation.

### 2. Subtract the two rectangles before taking limits

The curve $p(h)$ reaches $1$ at $h=512$. The last terms of the differentiated rectangles therefore need an estimate even as the truncation index $N$ grows. Multiply the rectangle with shifts $(s,t)$ by $J(t)$ and subtract the rectangle with shifts $(s,0)$. The identity $J(t)b_N(t)=a(N+t)$ pairs the two terms. [Errors](Errors.lean) bounds the integrated error there by $64N a(N)$, which tends to zero by Stirling’s formula. The other edge decays geometrically.

For $s>0$ and $t\ge0$, add the elementary density $(h-63)^{-1-2s-t}$ to the first integral and eight times this density to the second. Its integral from $64$ to infinity is $1/(2s+t)$. Denote the resulting finite integrals by $I(s,t)$ and $C(s,t)$, defined as `IX` and `CX` in [FluxDefs](FluxDefs.lean). Their cutoff arguments are suppressed below. The two limits in [Flux](Flux.lean) are

$$
\frac{E(t,t)}2+t^3 I(t,t)-\frac{t^2}{3}\longrightarrow
\frac{S(t)}{375J(t)^2},
$$

$$
\begin{aligned}
J(t)\big[E(s,t)&-(4s^2-2st+t^2)+s^3C(s,t)+t^3 I(s,t)\big]\\
&-\big[E(s,0)-4s^2+s^3 C(s,0)\big]\longrightarrow 0 .
\end{aligned}
$$

Here $0<t<1/12$ suffices. The filter `mesh` allows the upper integration endpoint to depend on $N$. This formulation controls the displayed combinations directly.

### 3. Extract three coefficients uniformly

[FluxBound](FluxBound.lean) bounds both regularized integrands by $K(h-63)^{-3/2}$ for complex first shifts of modulus below $1/16$, real second shifts in $[0,1/16)$ and $N\ge1$. [Schwarz](Schwarz.lean) repeatedly bounds the holomorphic divided difference at zero. Consequently, any weighted sum of samples at $t,2t,\ldots,6t$ annihilating powers of degree below $j$ gives an $O(t^j)$ bound with a constant independent of the cutoffs. [Control](Control.lean) passes that estimate through the finite integrals.

The weights in [Stencil](Stencil.lean) extract degrees $0,1,2$ exactly from polynomials of degree at most five. [EdgeTaylor](EdgeTaylor.lean), [Project](Project.lean) and [Bridge](Bridge.lean) apply these weights to the rectangular limit and combine the result with the triangular limit. With $v_j=m^{(j)}(0)/j!$ and $e_j(t)=E(v_j,m(t))$, the three low-order relations are

$$
\begin{aligned}
J(t)(e_0(t)-t^2)&=e_0(0)+O(t^3),\\
J(t)(e_1(t)+2t)&=e_1(0)+O(t^3),\\
J(t)(e_2(t)-4)&=e_2(0)-4+O(t^3).
\end{aligned}
$$

### 4. Determine the constant and finish the expansion

A second symmetric form $B$ (`selfForm`) satisfies
$B(m(at),m(bt))/t^2\to a^2-ab+b^2$ for $a,b>0$ by [SelfPairLimit](SelfPairLimit.lean). [GramAux](GramAux.lean) obtains $B_{00}=B_{01}=0$, $B_{02}=1$, $B_{11}=-1$ in the three vectors $v_0,v_1,v_2$. The two Gram determinants differ by a factor of $-8$. Combining that relation with the three expansions above gives $E_{00}=1/(2\pi^2)$ in [Frames](Frames.lean).

[FinishAux](FinishAux.lean) pairs two cubic Taylor errors, leaving an error of order six. [Combine](Combine.lean) then uses the gamma expansion $J(t)=1+2\pi^2t^2-62\zeta(3)t^3+O(t^4)$. Holomorphy extends the resulting right-hand expansion to a complex neighborhood in [ComplexExpansion](ComplexExpansion.lean). The result is

$$
S(t)=\frac{375}{4\pi^2}-125t^2+625\pi^2t^4-54250\zeta(3)t^5+O(t^6).
$$

[Taylor](Taylor.lean) converts coefficients to derivatives. [Harmonic](Harmonic.lean) uses the first derivative and the constant term to obtain the corollary.

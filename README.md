# Sun’s Conjectures 5.24 and 5.18

## Conjecture 5.24

**Derivative sums for a Ramanujan-type series and Sun’s Conjecture 5.24**

[Read the paper (PDF, 10 pages)](paper/Sun524.pdf) · [LaTeX source](paper/main.tex) · [Standalone ZIP](paper/Sun524-source.zip) · [Checksums](paper/SHA256SUMS.txt) · [Verification scripts](verification/)

[`Sun524.sun_conjecture_5_24`](https://github.com/nogongpal-pixel/Sun-Conjecture-5.24-5.18-paper/blob/d42dc1ea6b5d9671b4e6a9bbd7ef068deec97e08/lean/Sun524.lean) proves all five derivative sums. The [statement audit](https://github.com/nogongpal-pixel/Sun-Conjecture-5.24-5.18-paper/blob/d42dc1ea6b5d9671b4e6a9bbd7ef068deec97e08/lean/Audit.lean) displays the gamma quotient and uses Mathlib’s Riemann zeta function directly. The [proof guide](https://github.com/nogongpal-pixel/Sun-Conjecture-5.24-5.18-paper/blob/d42dc1ea6b5d9671b4e6a9bbd7ef068deec97e08/lean/README.md) explains how the Lean argument handles the limiting row, the bilateral sum and the Legendre moments.

## Conjecture 5.18

**Sun's Conjecture 5.18 and the shifted Almkvist–Guillera series**

[Read the paper (PDF, 10 pages)](paper518/Sun518.pdf) · [LaTeX source](paper518/main.tex) · [Standalone ZIP](paper518/sun518-source.zip) · [Checksums](paper518/SHA256SUMS.txt)

For [Sun’s equations (5.25)–(5.26)](https://arxiv.org/pdf/2603.29973v3#page=21), the manuscript studies the function

$$
g(x)=\frac{(532x^2+126x+9)\Gamma(6x+1)}{10^{6x}\Gamma(x+1)^6}.
$$

It gives the sums of the first five derivatives at the nonnegative integers as

$$
\left(0,-250,0,15000\pi^2,-6510000\zeta(3)\right).
$$

**[Lean 4 formalization of the manuscript](https://github.com/nogongpal-pixel/Sun-Conjecture-5.24-5.18-paper/tree/d6aeb99fa5422468d062148b4f3318378ddeaf06/lean/Manuscript)** · [Check the statements](https://github.com/nogongpal-pixel/Sun-Conjecture-5.24-5.18-paper/blob/d6aeb99fa5422468d062148b4f3318378ddeaf06/lean/AuditManuscript.lean) · [Main theorems](https://github.com/nogongpal-pixel/Sun-Conjecture-5.24-5.18-paper/blob/d6aeb99fa5422468d062148b4f3318378ddeaf06/lean/Manuscript.lean) · [Check proof dependencies and replay](https://github.com/nogongpal-pixel/Sun-Conjecture-5.24-5.18-paper/blob/d6aeb99fa5422468d062148b4f3318378ddeaf06/lean/ReplayManuscript.lean)

`Sun518.MS.sun_conjecture_5_18` proves all five derivative sums. Its proof follows Sections 2–7 through the triangular sum, analytic continuation across the two branches, the endpoint correction and the Mellin transform. The formalization also proves absolute convergence, the complex expansion through degree five and the harmonic-number corollary. The [section guide](https://github.com/nogongpal-pixel/Sun-Conjecture-5.24-5.18-paper/blob/d6aeb99fa5422468d062148b4f3318378ddeaf06/lean/Manuscript/README.md) explains the formal choices and gives commands to reproduce the checks.

The [earlier Lean proof](https://github.com/nogongpal-pixel/Sun-Conjecture-5.24-5.18-paper/tree/bff1d1d1c5c65a508b65efecfb98fb05c056e2c6/lean/Sun518) uses a different argument for Sections 5–7.

## Lean verification for both papers

The [5.24 replay](https://github.com/nogongpal-pixel/Sun-Conjecture-5.24-5.18-paper/blob/d42dc1ea6b5d9671b4e6a9bbd7ef068deec97e08/lean/Replay.lean) checked 1,071 declarations from 77 local modules. The [5.18 replay](https://github.com/nogongpal-pixel/Sun-Conjecture-5.24-5.18-paper/blob/d6aeb99fa5422468d062148b4f3318378ddeaf06/lean/ReplayManuscript.lean) checked 1,645 declarations from 110 local modules and confirmed all 39 required dependencies of the manuscript proof. The scripts preload external libraries, skip compiler-generated recursion helpers and recheck the mathematical declarations in a fresh Lean kernel. The audits report only `propext`, `Classical.choice` and `Quot.sound`.

To reproduce both checks in a separate checkout with [elan](https://github.com/leanprover/elan), use the combined revision below. It includes the same 5.24 proofs and audit scripts as [the 5.24 revision](https://github.com/nogongpal-pixel/Sun-Conjecture-5.24-5.18-paper/tree/d42dc1ea6b5d9671b4e6a9bbd7ef068deec97e08/lean). Both use Lean 4.24.0 and Mathlib v4.24.0.

```sh
git clone --branch lean/sun518-manuscript https://github.com/nogongpal-pixel/Sun-Conjecture-5.24-5.18-paper.git sun-lean
cd sun-lean
git checkout --detach d6aeb99fa5422468d062148b4f3318378ddeaf06
cd lean
lake exe cache get
lake build Sun524 Manuscript
lake env lean Audit.lean
lake env lean --run Replay.lean
lake env lean AuditManuscript.lean
lake env lean --run ReplayManuscript.lean
```

The author requested the investigations. OpenAI Codex developed both arguments, wrote the manuscripts, Lean proofs and verification scripts, and ran the checks. Independent human review is pending. No claim of priority or journal acceptance is made.

## Details for Conjecture 5.24

### The five identities

The problem is [Zhi-Wei Sun, *Various conjectural series identities*, Conjecture 5.24, equations (5.37)–(5.38)](https://arxiv.org/pdf/2603.29973v3#page=23). For the function

$$
g(x)=\frac{92x^3+54x^2+12x+1}{6x+1}
\frac{\Gamma(2x+1)^8\Gamma(3x+1)}{256^x\Gamma(x+1)^{13}\Gamma(6x+1)},
$$

the paper derives a single Taylor expansion near zero,

$$
S(t)=\sum_{n=0}^{\infty}g(n+t)
=\frac{12}{\pi^2}-6t^2+8\pi^2t^4-252\zeta(3)t^5+O(t^6).
$$

Multiplying the coefficients by the corresponding factorials gives the five derivative sums in order,

$$
\left(\sum_{n=0}^{\infty}g^{(j)}(n)\right)_{j=1}^{5}
=\left(0,-12,0,192\pi^2,-30240\zeta(3)\right).
$$

### Guide for reviewers

[Au, Example VIII](https://arxiv.org/abs/2312.14051v4) proved the constant term. [Uzunoğlu, §6.3 and Table 1](https://hexagonmath.org/pdf/2612.00076v1) outlined the first two derivative sums. The paper addresses all five together.

- **Sections 2–4** use a Wilf–Zeilberger pair to relate the translated sum to the alternating series in Sun’s Conjecture 5.13. The limiting row contributes $6/\pi^2$. The initial row contributes $84\zeta(3)$ to the fifth Taylor coefficient.
- **Sections 5–6** derive the needed expansion of the alternating series using a bilateral sum and odd Legendre moments. The expansion also follows from [Patel, Theorem 3.3](https://doi.org/10.5281/zenodo.21460870).
- **Section 7** combines the two fifth-order contributions. The factor $5!$ converts $(-336+84)\zeta(3)$ into the fifth derivative sum.

### Reproduce the checks

The [tagged releases](https://github.com/nogongpal-pixel/Sun-Conjecture-5.24-5.18-paper/releases) preserve earlier versions. The checksums in this branch cover the files linked above. Each standalone source ZIP contains only `main.tex`.

Run from the repository root. The checks were tested on Linux with Python 3.12, GNU Make and the versions pinned in [requirements.txt](requirements.txt).

```sh
make hashes
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
make check PYTHON=.venv/bin/python
```

| Script | What it checks |
| --- | --- |
| [algebra524.py](verification/algebra524.py) | 12 symbolic checks, including both telescoping identities and the final expansion |
| [grid524.py](verification/grid524.py) | Exact arithmetic at 99 grid points in Section 2 and seven points each in Sections 4 and 5 |
| [seed7.py](verification/seed7.py) | Numerical comparison with Au’s WZ seed at 180 parameter triples |
| [numeric524.py](verification/numeric524.py) | Harmonic expansions and Cauchy sums for orders 0–5, with absolute tolerance $10^{-120}$ |
| [interval524.py](verification/interval524.py) | Arb enclosures including tail bounds, using 200 terms at 640 bits and 330 terms at 1024 bits |

The numerical checks bound discrepancies at finite precision. They cannot establish exact equality or validate every analytic step in the paper.

### Rebuild either PDF

Extract the corresponding source ZIP in an empty directory and run the following with TeX Live. The timestamp matches this revision. PDF bytes can vary across TeX installations.

```sh
export SOURCE_DATE_EPOCH=1797811200 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex || exit 1
done
```

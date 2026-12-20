# Sun’s Conjectures 5.24 and 5.18

## Conjecture 5.24

**Derivative sums for a Ramanujan-type series and Sun’s Conjecture 5.24**

[Read the paper (PDF, 10 pages)](paper/Sun524.pdf) · [LaTeX source](paper/main.tex) · [Standalone ZIP](paper/Sun524-source.zip) · [Verification scripts](verification/)

**AI-generated proof candidate.** OpenAI Codex developed the mathematical argument, drafted the manuscript, and wrote and ran the verification scripts. Independent human review is pending. A subsequent [Lean 4 proof of all five identities](https://github.com/nogongpal-pixel/Sun-Conjecture-5.24-5.18-paper/tree/lean/sun524/lean) is available on the `lean/sun524` branch. This repository makes no claim of priority.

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

**[Lean 4 formalization of the manuscript](https://github.com/nogongpal-pixel/Sun-Conjecture-5.24-5.18-paper/tree/lean/sun518-manuscript/lean/Manuscript)** · [Check the statements](https://github.com/nogongpal-pixel/Sun-Conjecture-5.24-5.18-paper/blob/lean/sun518-manuscript/lean/AuditManuscript.lean) · [Main theorems](https://github.com/nogongpal-pixel/Sun-Conjecture-5.24-5.18-paper/blob/lean/sun518-manuscript/lean/Manuscript.lean) · [Check proof dependencies and replay](https://github.com/nogongpal-pixel/Sun-Conjecture-5.24-5.18-paper/blob/lean/sun518-manuscript/lean/ReplayManuscript.lean)

The `lean/sun518-manuscript` branch follows Sections 2–7 through the triangular sum, analytic continuation across the two branches, the endpoint correction and the Mellin transform. It proves all five identities, absolute convergence, the complex expansion through degree five and the harmonic-number corollary. The [section guide](https://github.com/nogongpal-pixel/Sun-Conjecture-5.24-5.18-paper/blob/lean/sun518-manuscript/lean/Manuscript/README.md) explains the formal choices and gives commands to reproduce the checks.

The [earlier Lean proof](https://github.com/nogongpal-pixel/Sun-Conjecture-5.24-5.18-paper/tree/lean/sun518/lean/Sun518) uses a different argument for Sections 5–7. The PDF preserves the original manuscript and its verification note from the time of writing.

OpenAI Codex developed the proof, wrote the manuscript and verification scripts, and produced the Lean formalization. The last page describes the use of AI. Independent human review is pending. This is a public manuscript, with no claim of priority or journal acceptance.

## Details for Conjecture 5.24

### The five identities

The problem is [Zhi-Wei Sun, *Various conjectural series identities*, Conjecture 5.24, equations (5.37)–(5.38)](https://arxiv.org/pdf/2603.29973v3#page=23). For the function

$$
g(x)=\frac{92x^3+54x^2+12x+1}{6x+1}
\frac{\Gamma(2x+1)^8\Gamma(3x+1)}{256^x\Gamma(x+1)^{13}\Gamma(6x+1)},
$$

the proposed argument gives a single Taylor expansion near zero,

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
- **Section 7** combines the two fifth-order contributions. The factor $5!$ converts $(-336+84)\zeta(3)$ into the proposed fifth derivative sum.

### Reproduce the checks

The [v1.0.0 release](https://github.com/nogongpal-pixel/Sun-Conjecture-5.2-paper/releases/tag/v1.0.0) links to the PDF, a standalone ZIP containing only `main.tex`, and their [checksums](paper/SHA256SUMS.txt). The full repository archive includes the scripts below.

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

To rebuild the PDF with TeX Live, run `make pdf`. This runs pdfLaTeX three times and replaces `paper/Sun524.pdf`. Check the original files with `make hashes` before rebuilding because PDF metadata can change.

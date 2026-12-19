#!/usr/bin/env python3
"""Check arXiv:2603.29973v3, (5.37)–(5.38) and Remark 5.24.

The harmonic expansion and a 16-point Cauchy sum must agree with each
other and the six proposed values within 10**(-digits) in absolute error.
Both approximations have analytic error budgets below 10**(-digits-4)
in exact arithmetic. The mpmath rounding error is not certified.

Here are the bounds used to choose the parameters. Write g(z)=P(z)B(z)/
(6z+1), where B is the gamma quotient including 256**(-z). On |t|<=1/12,
|B(t)|<5 by the log-Gamma series: the linear gamma terms cancel and
log|B| <= log(256)/12 + sum r**2/(1-r) for r=2/12 (8 times), 3/12,
1/12 (13 times), 6/12. In the recurrence B(z+1)/B(z) at z=k+t, only
(z+1/2)/(z+1/6) can have modulus above one among the seven ratios.
Its modulus is at most 5 for k=0 and 17/13 for k>=1. Including 4/27,
the full ratio is below 1 at k=0 and below 1/5 afterwards.
Hence |g(k+t)| <= 8000*(k+1)**3/5**k, using |6z+1| >= 1/2.

Since sum (j+1)**3/5**j < 5, Cauchy's bound for the omitted tail k>=N
at orders m=0..5 is K*(N+1)**3/5**N with K=40000*5!*12**5. On the
circle of radius h, the 16-point filter for order m also picks up Taylor
coefficients of orders m+16, m+32, ... . Their total error is at most
K*r/(1-r) for r=(12*h)**16. The extra 5*log10(1/h) working digits in
the Cauchy sum compensate for the division by h**m.
"""

import argparse
from math import comb, factorial

from mpmath import mp


ORDER = 5
POINTS = 16
BOUND = 40_000 * factorial(ORDER) * 12**ORDER


def parameters(digits):
    """Use integer comparisons so the analytic error budgets are explicit."""
    scale = BOUND * 10**(digits + 4)
    count = 1
    while 5**count <= scale * (count + 1)**3:
        count += 1
    exponent = 1
    while 10**(POINTS * exponent) <= (scale + 1) * 12**POINTS:
        exponent += 1
    return count, exponent


def harmonic_sums(count):
    """Expand the logarithm of A(k+t)/(6(k+t)+1) using Gamma(6k+2)."""
    harmonic = [[mp.zero] for _ in range(ORDER + 1)]
    zeta = [mp.zero, mp.zero] + [mp.zeta(m) for m in range(2, ORDER + 1)]
    log_base = mp.log(256)
    totals = [mp.zero] * (ORDER + 1)
    for k in range(count):
        for n in range(len(harmonic[1]), 6*k + 2):
            inv = mp.one / n
            power = inv
            for row in harmonic[1:]:
                row.append(row[-1] + power)
                power *= inv

        # m * [t**m] log(weight), with Euler's constant cancelling at m=1.
        log_derivative = [mp.zero]
        for m in range(1, ORDER + 1):
            row, z = harmonic[m], zeta[m]
            value = (8 * 2**m * (z - row[2*k]) + 3**m * (z - row[3*k])
                     - 13 * (z - row[k]) - 6**m * (z - row[6*k + 1]))
            log_derivative.append((-1)**m * value)
        log_derivative[1] -= log_base

        numerator = comb(2*k, k)**7
        denominator = 256**k * (6*k + 1) * comb(6*k, 3*k) * comb(3*k, k)
        weight = [mp.mpf(numerator) / denominator]
        for m in range(1, ORDER + 1):
            weight.append(mp.fsum(log_derivative[j] * weight[m-j]
                                  for j in range(1, m+1)) / m)
        poly = (92*k**3 + 54*k**2 + 12*k + 1, 276*k**2 + 108*k + 12, 276*k + 54, 92)
        for m in range(ORDER + 1):
            totals[m] += mp.fsum(c * weight[m-j] for j, c in enumerate(poly[:m+1]))
    return [factorial(m) * val for m, val in enumerate(totals)]


def shifted_sum(t, count):
    """Evaluate the translated series without using any derivative formulas."""
    t = mp.convert(t)
    weight = mp.gamma(2*t + 1)**8 * mp.gamma(3*t + 1) / (
        mp.power(256, t) * mp.gamma(t + 1)**13 * mp.gamma(6*t + 1)
    )
    total = mp.zero
    for k in range(count):
        z = k + t
        total += weight * (((92*z + 54)*z + 12)*z + 1) / (6*z + 1)
        weight *= (2*z + 1)**7 / (24 * (z + 1)**5 * (6*z + 1) * (6*z + 5))
    return total


def cauchy_sums(count, exponent):
    h = mp.power(10, -exponent)
    # Real Taylor coefficients allow pairing conjugate nodes.
    values = []
    for j in range(POINTS//2 + 1):
        root = mp.expjpi(mp.mpf(2*j) / POINTS)
        multiplicity = 1 if j in (0, POINTS//2) else 2
        values.append((root, multiplicity * shifted_sum(h*root, count)))
    return [
        mp.fsum(mp.re(value / root**m) for root, value in values)
        * factorial(m) / (POINTS * h**m)
        for m in range(ORDER + 1)
    ]


def check(digits):
    count, exponent = parameters(digits)
    with mp.workdps(digits + 25):
        harmonic = harmonic_sums(count)
        with mp.extradps(ORDER * exponent):
            cauchy = cauchy_sums(count + 3, exponent)
        targets = [12/mp.pi**2, 0, -12, 0, 192*mp.pi**2, -30240*mp.zeta(3)]
        tolerance = mp.power(10, -digits)
        print(f"Absolute tolerance 1e-{digits}, terms {count} and {count+3}, "
              f"dps {mp.dps} and {mp.dps+ORDER*exponent}, radius 1e-{exponent}")
        print("order   |harmonic-target|    |Cauchy-target|   |harmonic-Cauchy|")
        passed = True
        for m, target in enumerate(targets):
            a, b = harmonic[m], cauchy[m]
            errors = abs(a-target), abs(b-target), abs(a-b)
            print(f"{m:5d}" + "".join(f"{mp.nstr(e, 6):>19}" for e in errors))
            passed &= all(e < tolerance for e in errors)
        if not passed:
            raise SystemExit("Numerical check failed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Numerical checks for Sun's Conjecture 5.24")
    parser.add_argument("--digits", type=int, default=120, help="absolute tolerance 10^-digits")
    args = parser.parse_args()
    if args.digits < 1:
        parser.error("--digits must be positive")
    check(args.digits)

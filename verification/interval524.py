"""Enclose the first six sums for arXiv:2603.29973v3, Conjecture 5.24.

Install python-flint==0.9.0. The input is the printed Gamma quotient,
absorbing 6*x+1 into Gamma(6*x+2). Each index is evaluated independently
as a degree-five Taylor series with Arb ball coefficients. No WZ formula,
shift recurrence or target values are used in evaluating the partial sum.

Tail bound for |t|<=1/12. Write g(z)=P(z)B(z)/(6z+1), as in the paper.
The absolute value of log B(t) is bounded by
  log(256)/12 + sum c*u**2/(1-u),
where (c,u) runs through (8,2/12),(1,3/12),(13,1/12),(1,6/12).
This follows from the log Gamma series (linear Gamma terms cancel and
zeta(j)/j <= 1 for j>=2). Hence |B(t)| < 5. The modulus of B(z+1)/B(z)
is bounded by (4/27)*|(z+1/2)/(z+1/6)|, as all remaining factors have
modulus at most one. For z=k+t, the last ratio is at most
1+(1/3)/(k+1/12), i.e. 5 if k=0, and <=17/13 if k>=1.
Thus |B(k+t)| <= 25/5**k. Since |P(k+t)| <= 159*(k+1)**3 and
|6*(k+t)+1| >= 1/2, |g(k+t)| <= 8000*(k+1)**3/5**k.

For k=N+j we use k+1 <= (N+1)*(j+1) and sum (j+1)**3/5**j < 5.
Cauchy's inequality now gives the derivative tail below. Including this
tail and Arb rounding, the difference from the target must contain zero
and be strictly smaller in absolute value than the specified tolerance.
This certifies a small error, not exact equality.
"""

from math import factorial

from flint import arb, arb_series, ctx


def partial_sum(count):
    total = arb_series([0])
    log256 = arb(256).log()
    for k in range(count):
        x = arb_series([k, 1])
        poly = 92*x**3 + 54*x**2 + 12*x + 1
        total += (poly * (2*x+1).gamma()**8 * (3*x+1).gamma()
                  * (-x*log256).exp() * (x+1).rgamma()**13 * (6*x+2).rgamma())
    if total.prec < 6:
        raise ArithmeticError("Truncation below order five")
    return total


def check(count, bits, digits):
    ctx.prec = bits
    ctx.cap = 6
    total = partial_sum(count)
    pi2 = arb.pi()**2
    targets = [12/pi2, 0, -12, 0, 192*pi2, -30240*arb(3).zeta()]
    tolerance = arb(1)/10**digits
    print(f"N={count}, bits={bits}, absolute tolerance=1e-{digits}")
    print("j   tail upper bound            full residual enclosure")
    for j, target in enumerate(targets):
        tail = arb(40000 * factorial(j) * 12**j * (count+1)**3) / 5**count
        residual = factorial(j)*total[j] - target + arb(0, tail.upper())
        if not (residual.contains(0) and residual.abs_upper() < tolerance):
            raise ArithmeticError(f"order {j}: {residual}")
        print(f"{j}   {tail.str(7):29} {residual.str(7)}")


if __name__ == "__main__":
    check(200, 640, 110)
    check(330, 1024, 200)

"""Exact rational identities from paper/main.tex, with no floating arithmetic.

Checks the two WZ pairs after removing the common hypergeometric factors,
the boundary reductions, selected elementary identities and the final jet.
The convergence arguments and infinite sum evaluations are in the proof.
"""

from sympy import S, Rational, cancel, diff, expand, limit, oo, radsimp, rf, sqrt, symbols

x, k, m = symbols("x k m")
h = S.Half


def verify(label, residual):
    reduced = radsimp(cancel(residual))
    if reduced != 0:
        raise ArithmeticError(f"{label} failed: {reduced}")
    print("ok ", label)


def check_pair():
    P = 92*x**3 + 54*x**2 + 12*x + 1
    p = 20*x**2 + 8*x + 1
    H = 2*x**4*(x-1)*(2*x+1)**2/(2*x-1)**4
    L = ((2*x+1)*(92*x**3 - 6*x**2 - 14*x + 3)
         + 4*k*(k+3*x)*(20*x**2 + 8*x - 3))
    D = (x*(2*x+1)**2*(4*k**2-1)**2*L
         / (16*(x+1)*(2*x-1)**4*(4*k-2*x-1)*(4*k+6*x+1)))
    r = 4*(x+h)**8/((x+1)**5*rf(3*x+h, 3))
    original_ratio = (rf(2*x+1, 2)**8*rf(3*x+1, 3)
                      / (256*(x+1)**13*rf(6*x+1, 6)))
    verify("Gamma recurrence for B", r-original_ratio)
    u = (rf(2*k+h-x, 2)/rf(2*k+h+3*x, 2)
         * ((k+x+h)*(k+x-h)/((k+h)*(k+1+h)))**2)
    v = ((-x-h)/(2*k-x-h)*rf(3*x+h, 3)/rf(2*k+3*x+h, 3)
         * ((k+x+h)*(k+x-h)/((x+h)*(x-h)))**2)
    verify("(2.4) WZ for 5.24",
           r*v*(2*k+x+1)*H.subs(x, x+1) - (2*k+x)*H
           - u*D.subs(k, k+1) + D)

    M = x**4*(6*x-1)*(3*h-x)/(2*x-1)**4
    N = -2*x**4/(2*x-1)**2
    q = (x+h)**5/(4*(x+1)**5)
    verify("(2.5) k=0, divided by B",
           D.subs(k, 0) - r*M.subs(x, x+1) + M + P/(48*(6*x+1)))
    verify("(2.5) k=infinity, divided by C",
           limit(D/k**4, k, oo)*(2*x-1)**2/16
           + q*N.subs(x, x+1) + N + p/64)

    w = (4*k**2-1)**(-2)
    verify("discrete primitive for 2k w_k",
           2*k*w - ((2*k-1)**(-2) - (2*k+1)**(-2))/4)
    dl = diff(u, x).subs(x, 0)/u.subs(x, 0)
    pf = (m**(-3) - 1/(2*m**2) + (1/(m-2)-1/m)/4
          + 8*(1/m - 1/(2*m-1) - 1/(2*m+1)))
    verify("partial fractions after summation by parts",
           dl.subs(k, (m-1)/2)/(4*m**2) - pf)

    V = 8*x*(4*k+2*x+1)
    Z = 8*k**2 + (24*x+4)*k + p
    verify("(5.3) WZ for 5.13",
           V + q*V.subs(x, x+1)*((1+x)/(1+x+k))**4
           - Z + Z.subs(k, k+1)*((k+h)/(1+x+k))**4)
    return H, M, N


def check_peak():
    a = (sqrt(3)-1)/2
    verify("saddle point", 2*a*(1+a)-1)
    verify("curvature -24",
           4*(-1/(1-2*a) + 1/(1+a) - 1/a - 1/(3+2*a)) + 24)
    verify("Gaussian coefficient after multiplying by pi^2",
           (1+2*a)/(16*(1+a)**2*a**2*sqrt(12)) - Rational(1, 8))


def check_jet(H, M, N):
    ell, z, pi = symbols("log2 zeta3 pi", nonzero=True)
    B = 1-8*ell*x
    A = 1-12*ell*x
    J = S.One/4 + (S.One/4 - 4*ell + 7*z/8)*x

    def jet(expr):
        return expand(expr.series(x, 0, 6).removeO())

    correction = jet(48*(A*N - B*M - B*H*J))
    verify("order-five correction", correction - 84*z*x**5)
    cosine = 1 - pi**2*x**2/2 + pi**4*x**4/24
    companion = 8*cosine/pi**2 + 8*pi**2*x**4 - 448*z*x**5
    total = jet(6/pi**2 + Rational(3, 4)*cosine*companion + correction)
    verify("(1.2) final Taylor expansion",
           total - (12/pi**2 - 6*x**2 + 8*pi**2*x**4 - 252*z*x**5))


if __name__ == "__main__":
    factors = check_pair()
    check_peak()
    check_jet(*factors)

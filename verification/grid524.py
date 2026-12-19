"""Exact interpolation checks for Lemma 2.1, Section 4 and Lemma 5.1.

Only integer factorials and rational arithmetic are needed. Multiplying each
term in (2.4) by the factor after (2.6), divided by B(x)W(x,k), gives the
four polynomials below by the factorial and Pochhammer recurrences. The
bidegree of their sum in (x,k) is at most (10,8). Thus values at 11 x 9
distinct grid points suffice to verify vanishing. The degree bounds and
reduction from gamma factors are mathematical inputs to this check.
"""

from fractions import Fraction as Q
from math import factorial, prod


def rising(a, m):
    return prod((a+j for j in range(m)), start=Q(1))


def common(x, k):
    h = Q(1, 2)
    B = Q(factorial(2*x)**8 * factorial(3*x),
          256**x * factorial(x)**13 * factorial(6*x))
    W = (rising(h-x, 2*k) / rising(h+3*x, 2*k)
         * (rising(x+h, k)*rising(x-h, k)/(rising(h, k)*rising(1+h, k)))**2)
    return B*W


def L(x, k):
    return ((2*x+1)*(92*x**3-6*x**2-14*x+3)
            + 4*k*(k+3*x)*(20*x**2+8*x-3))


def F(x, k):
    H = Q(2*x**4*(x-1)*(2*x+1)**2, (2*x-1)**4)
    return common(x, k)*(2*k+x)*H


def G(x, k):
    D = Q(x*(2*x+1)**2*(4*k**2-1)**2*L(x, k),
          16*(x+1)*(2*x-1)**4*(4*k-2*x-1)*(4*k+6*x+1))
    return common(x, k)*D


def verify_grid():
    for x in range(2, 13):
        for k in range(9):
            b, c = 4*k-2*x, 4*k+6*x
            factor = Q(16*(x+1)*(2*x-1)**4*(b-1)*(c+1)*(c+3)*(c+5),
                       x*(2*x+1)**2) / common(x, k)
            z = (4*(k+x)**2-1)**2
            raw = (F(x+1, k), -F(x, k), -G(x, k+1), G(x, k))
            terms = (
                -4*(2*x+1)*(2*x+3)**2*(2*x-1)**2*(2*k+x+1)*z,
                -32*x**3*(x**2-1)*(2*k+x)*(b-1)*(c+1)*(c+3)*(c+5),
                -(b*b-1)*z*L(x, k+1),
                (c+3)*(c+5)*(4*k*k-1)**2*L(x, k),
            )
            if sum(raw) or tuple(v*factor for v in raw) != terms or sum(terms):
                raise ArithmeticError(f"Section 2, x={x}, k={k}")
    print("Section 2: 99 exact grid points, four summands and zero sum")


def verify_correction():
    # Multiply by m^3 (m-2)^2 (2m-1)(2m+1). Degree at most 6.
    for k in range(7):
        m = Q(2*k+1)
        dl = -8/(2*m-1)-8/(2*m+1)+4/m+4/(m-2)
        lhs = 1/(m*(m-2))**2 + dl/(4*m**2)
        rhs = (((m-2)**(-2)-m**(-2))/4 + m**(-3)
               + 8*(1/m-1/(2*m-1)-1/(2*m+1)))
        if lhs != rhs:
            raise ArithmeticError(f"Section 4, m={m}")
    print("Section 4: 7 exact values of the odd-index partial fraction identity")


def verify_bilateral():
    # Homogeneous polynomial of degree 6. Set v=1 and vary u.
    for u in range(7):
        if (2*u**2-2*u+1)*(u+1)**4 != (2*u**2+6*u+5)*u**4+(2*u+1):
            raise ArithmeticError(f"Section 5, u={u}")
    print("Section 5: 7 exact values of the homogeneous identity at v=1")


if __name__ == "__main__":
    verify_grid()
    verify_correction()
    verify_bilateral()

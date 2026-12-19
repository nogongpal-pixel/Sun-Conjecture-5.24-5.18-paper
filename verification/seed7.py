"""Numerical cross-check of the normalization after (2.3), separate from the proof.

Au, arXiv:2312.14051v4, p. 8, Section 3.3, item (11).
Run with mpmath 1.3.0 from the project's requirements.txt.
"""

from mpmath import mp


def seed7(a, b, d, e, k):
    h = mp.mpf("0.5")
    numerator = [
        a-b+h, a+k, b+2*k, d+k, e+k, 2*a-b-2*d+1,
        -a+b+e+h, -2*a+b+2*d+2*e, 2*a-b-d-e+k+h,
    ]
    denominator = [
        b, d, e, k+1, a-b-d+h, -2*a+b+2*e, 2*a-b+2*k+1, -a+d+e,
        a-d+k+1, a-e+k+1, 2*a-b-d-e+h, -a+b+d+e+k+h,
    ]
    return mp.expjpi(a+e) * (a+2*k) * mp.gammaprod(numerator, denominator)


def specialized(x, k):
    h = mp.mpf("0.5")
    return seed7(x+1, 1+h-x, x, x, k-h)


def weight(x, k):
    h = mp.mpf("0.5")
    return (mp.rf(h-x, 2*k) / mp.rf(h+3*x, 2*k)
            * (mp.rf(x+h, k)*mp.rf(x-h, k)/mp.rf(h, k)/mp.rf(1+h, k))**2)


def first_component(x, k):
    b = (mp.gamma(2*x+1)**8 * mp.gamma(3*x+1)
         / (256**x * mp.gamma(x+1)**13 * mp.gamma(6*x+1)))
    factor = 2*x**4 * (x-1) * (2*x+1)**2 / (2*x-1)**4
    return b * weight(x, k) * (2*k+x) * factor


def check():
    h = mp.mpf("0.5")
    errors = []
    for t in map(mp.mpf, ["0.0001", "0.017", "0.05", "0.08", "0.0833"]):
        for n in (0, 1, 2, 6, 15, 50):
            x = n+t
            phase = 4*mp.pi * mp.expjpi(2*x+1)
            gamma_ratio = phase * mp.gamma(x)*mp.gamma(1-x) / (mp.gamma(x+h)*mp.gamma(h-x))
            multiplier = phase * mp.cot(mp.pi*x)
            initial = specialized(x, 0)
            for k in (0, 1, 2, 8, 20, 60):
                value = specialized(x, k)
                ratios = (
                    value / initial / ((2*k+x)*weight(x, k)/x),
                    initial / first_component(x, 0) / gamma_ratio,
                    value / first_component(x, k) / multiplier,
                    specialized(x+1, k) / first_component(x+1, k) / multiplier,
                )
                residuals = tuple(abs(r-1) for r in ratios)
                if not all(err < mp.mpf("1e-104") for err in residuals):
                    raise ArithmeticError((t, n, k, residuals))
                errors.append(residuals)
    print(len(errors), "triples (t, n, k)")
    for label, values in zip(("row", "base", "full", "period"), zip(*errors)):
        print(label, mp.nstr(max(values), 7))


if __name__ == "__main__":
    with mp.workdps(115):
        check()

import Sun518.Defs

/-! # Regular kernels for the triangular summation

In the pairing of the monomials, collect the coefficients of the six
monomials of degree at most two in `x` and `y` over a common denominator.
This cancels all factors of `h - 512` in the denominator. -/

noncomputable section
namespace Sun518

def Rnum (h x y : ℝ) : ℝ :=
    4 * (h-8)^2 * (h+64) * (h+256)^2 * x^2
  - 2 * (h-512) * (h-8) * (h+64) * (h+16) * (h+256) * (x*y)
  + (h-512)^2 * (h+64) * (h+16)^2 * y^2
  + 48 * h * (5*h^2 + 208*h - 20992) * (h+256) * x
  - 24 * h * (41*h^2 - 1664*h - 163840) * (h+16) * y
  - 120 * h * (h+64) * (h^2 - 88*h + 4096)

def R (h x y : ℝ) : ℝ := M h * Rnum h x y / ((h+16)^2 * (h+256)^3)

def kNum (h x : ℝ) : ℝ :=
    -8 * (5*h^3 + 1736*h^2 + 956416*h + 2621440) * x^2
  + 288 * h * (43*h - 4352) * x
  + 144 * h * (13*h - 512)

def kDiag (h x : ℝ) : ℝ := M h * kNum h x / (15 * (h+256)^3)

end Sun518

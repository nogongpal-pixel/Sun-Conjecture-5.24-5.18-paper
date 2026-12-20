import Sun524.Defs

/-! # The regularized odd Legendre coefficients -/

noncomputable section
namespace Sun524

def fVal (n : ℕ) : ℝ :=
  if Odd n then
    -(Real.pi/2)*(Real.Gamma (((n:ℝ)+1)/2) / Real.Gamma (((n:ℝ)+2)/2))^2
  else 0

def hVal (n : ℕ) : ℝ :=
  if Odd n then -Real.pi / ((n:ℝ)+1/2) else 0

def coeff (n : ℕ) : ℝ := ((n:ℝ)+1/2)*(fVal n - hVal n)

end Sun524

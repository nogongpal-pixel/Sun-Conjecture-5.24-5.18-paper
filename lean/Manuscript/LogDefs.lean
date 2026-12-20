import Sun518.Defs

/-! # Density and endpoint correction in Section 6 -/

noncomputable section
namespace Sun518.MS

def density (t q : ℝ) : ℝ := Real.exp (t*L q) / q

def correction (t q : ℝ) : ℝ :=
  Real.exp (2*t*L q) - 1 - 2*t*L q - 2*t^2*L q^2

end Sun518.MS

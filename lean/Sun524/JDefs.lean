import Sun524.WZDefs

/-! # Complex recurrence for the correction series -/

noncomputable section
namespace Sun524

/-- The complex extension of the successive-term ratio for `W`. -/
def uc (z : ℂ) (k : ℕ) : ℂ :=
  ((2 * (k : ℂ) + 1/2 - z) * (2 * (k : ℂ) + 3/2 - z)) /
    ((2 * (k : ℂ) + 1/2 + 3*z) * (2 * (k : ℂ) + 3/2 + 3*z)) *
    ((((k : ℂ) + z + 1/2) * ((k : ℂ) + z - 1/2)) /
      (((k : ℂ) + 1/2) * ((k : ℂ) + 1 + 1/2)))^2

end Sun524

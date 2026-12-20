import Manuscript.LogDefs
import Manuscript.Defs

/-! # Three coefficients in the boundary pairing -/

noncomputable section
namespace Sun518.MS

def abg (t b : ℝ) (j : ℕ) :=
  (-1:ℝ)^j * t^3 * (∫ q in (0:ℝ)..b, density t q * phi (2-j) q)

end Sun518.MS

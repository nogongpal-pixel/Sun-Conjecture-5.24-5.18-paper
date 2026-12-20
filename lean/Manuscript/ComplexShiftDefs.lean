import Manuscript.Defs

/-! # Complex shifts of the normalized hypergeometric series -/

noncomputable section
namespace Sun518.MS

def coeff (z : ℂ) : ℕ → ℂ
  | 0 => 1
  | n+1 => (((n:ℂ)+z+1/6)*((n:ℂ)+z+1/2)*((n:ℂ)+z+5/6)) /
      ((n:ℂ)+z+1)^3 * coeff z n

def T (z : ℂ) (q : ℝ) := ∑' n : ℕ, coeff z n * (q:ℂ)^n

def Fc (z : ℂ) (q : ℝ) := Complex.exp (z * L q) * T z q

end Sun518.MS

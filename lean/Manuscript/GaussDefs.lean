import Sun518.Defs

/-! # The zero-balanced Gauss hypergeometric series from Section 5 -/

noncomputable section
namespace Sun518.MS

/-- The rising factorial of a real argument. -/
def rising (a : ℝ) (n : ℕ) := ∏ k ∈ Finset.range n, (a + k)

/-- Coefficients of the Gauss function with parameters 1/6, 5/6, 1. -/
def gaussCoeff (n : ℕ) : ℝ :=
  (rising (1/6) n / rising 1 n) * (rising (5/6) n / rising 1 n)

def H (v : ℝ) : ℝ := ∑' n : ℕ, gaussCoeff n * v^n

end Sun518.MS

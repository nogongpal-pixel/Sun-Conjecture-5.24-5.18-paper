import Sun524.WZDefs

/-! # The negative-index contribution, indexed by `m = k + 1` -/

noncomputable section
namespace Sun524

def mTerm (t : ℝ) (k : ℕ) : ℝ :=
  (2*((k:ℝ)+1)-t-1/2)*(poch (1-t) k / poch (1/2) (k+1))^4

def mSum (t : ℝ) : ℝ := ∑' k : ℕ, mTerm t k

/-- Subtract the leading asymptotic term before taking the sum. -/
def regTerm (t : ℝ) (k : ℕ) : ℝ :=
  mTerm t k - 2*Real.pi^2 / Real.Gamma (1-t)^4 / ((k:ℝ)+1)^(1+4*t)

def regSum (t : ℝ) : ℝ := ∑' k : ℕ, regTerm t k

end Sun524

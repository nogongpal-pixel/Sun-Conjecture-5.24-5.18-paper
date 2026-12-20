import Sun518.MomentDefs

/-! # Pairings of the three basis vectors with the shifted moment vector -/

noncomputable section
namespace Sun518

def e (j : ℕ) (t : ℝ) : ℝ := edgeForm (vec j) (mom t)

end Sun518

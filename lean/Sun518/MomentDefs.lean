import Sun518.Defs

/-! # Moments and the two pairings at the common point -/

noncomputable section
namespace Sun518

def mom (t : ℝ) (j : ℕ) : ℝ := ∑' n : ℕ, w t u n * ((n:ℝ)+t)^j

def selfB (x y : ℝ) : ℝ := (1-u)*(x^2-x*y+y^2) - u/2*(x+y) - 5*u/36

def selfForm (x y : ℕ → ℝ) : ℝ :=
  (1-u)*(x 2*y 0 - x 1*y 1 + x 0*y 2) - u/2*(x 1*y 0 + x 0*y 1) - 5*u/36*x 0*y 0

def edgeForm (x y : ℕ → ℝ) : ℝ :=
  (196*(x 2*y 0 + x 1*y 1 + x 0*y 2) + 15*(x 1*y 0 + x 0*y 1) - 3*x 0*y 0)/125

def edge (s t : ℝ) : ℝ := edgeForm (mom s) (mom t)

def vec (j i : ℕ) : ℝ := iteratedDeriv j (fun t => mom t i) 0 / j.factorial

end Sun518

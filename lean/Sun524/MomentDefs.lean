import Sun524.Defs

/-! # Angular factors of the two odd Legendre moments -/

noncomputable section
namespace Sun524

def fMom (t : ℝ) : ℝ := t - Real.pi/2

def hMom (t : ℝ) : ℝ := Real.pi/2 * (Real.sin (t/2) - Real.cos (t/2))

end Sun524

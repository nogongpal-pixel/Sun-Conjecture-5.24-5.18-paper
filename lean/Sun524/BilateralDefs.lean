import Sun524.WZDefs

/-! # The nonnegative half of Guillera's bilateral series -/

noncomputable section
namespace Sun524

def b (t : ℝ) (k : ℕ) : ℝ := (poch (1/2) k / poch (1+t) k)^4

def V (t : ℝ) (k : ℕ) : ℝ := 8*t*(4*(k:ℝ)+2*t+1)*b t k

def Z (t : ℝ) (k : ℕ) : ℝ := (8*(k:ℝ)^2+(24*t+4)*k+p t)*b t k

def q (t : ℝ) : ℝ := (t+1/2)^5/(4*(t+1)^5)

def Y (t : ℝ) : ℝ := ∑' k : ℕ, V t k

end Sun524

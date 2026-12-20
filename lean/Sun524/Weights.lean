import Sun524.WZDefs

/-! # Normalized factors in the discrete Laplace calculation -/
noncomputable section
open Real
namespace Sun524

def weight (y : ℝ) : ℝ := Gamma (y+1/2) / exp (y * log y - y)

def K (x : ℝ) : ℝ := (4:ℝ)^x * H x * (x-1/2)^2 / (4 * Real.pi * Real.sqrt Real.pi) *
  (Real.Gamma (x+1/2) / Real.Gamma (x+1))^5

def kNorm (x : ℝ) : ℝ := K x / ((4:ℝ)^x * x^2 * Real.sqrt x)

def invWeight (y : ℝ) : ℝ := exp (y * log y - y) / Gamma (y+1/2)

def amp (x : ℝ) (k : ℕ) : ℝ :=
  kNorm x * ((1+2*((k:ℝ)/x)) / ((1+k/x-1/(2*x))^2 * (k/x+1/(2*x))^2)) *
  (weight (x+k)^4 / weight k ^ 4 * invWeight (x-2*k) / weight (3*x+2*k))

end Sun524

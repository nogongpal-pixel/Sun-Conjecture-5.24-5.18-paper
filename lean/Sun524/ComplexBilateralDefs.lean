import Sun524.WZDefs

/-! # Complex bilateral summands on the right half-plane -/
noncomputable section
namespace Sun524

def pochC (z : ℂ) (n : ℕ) : ℂ := ∏ j ∈ Finset.range n, (z + j)

def vn (z : ℂ) (k : ℕ) : ℂ :=
  8*z*(-4*((k:ℂ)+1)+2*z+1) * (pochC (-z) (k+1) / pochC (1/2) (k+1))^4

def vp (z : ℂ) (k : ℕ) : ℂ :=
  8*z*(4*(k:ℂ)+2*z+1) * (pochC (1/2) k / pochC (1+z) k)^4

def Ac (z : ℂ) : ℂ :=
  (4:ℂ)^(-z) * (Complex.Gamma (z+1/2) / (Real.sqrt Real.pi * Complex.Gamma (1+z)))^5

def bilateral (z : ℂ) : ℂ := Ac z * ((∑' k : ℕ, vp z k) + ∑' k : ℕ, vn z k)

end Sun524

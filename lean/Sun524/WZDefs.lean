import Sun524.Defs

/-! # The Wilf–Zeilberger pair and the comparison series -/
noncomputable section
namespace Sun524

def poch (a : ℝ) (m : ℕ) : ℝ := ∏ j ∈ Finset.range m, (a + j)

def W (x : ℝ) (k : ℕ) : ℝ :=
  poch (1/2-x) (2*k) / poch (1/2+3*x) (2*k) *
    ((poch (x+1/2) k * poch (x-1/2) k) / (poch (1/2) k * poch (1+1/2) k))^2

def H (x : ℝ) : ℝ := 2*x^4*(x-1)*(2*x+1)^2 / (2*x-1)^4

def L (x k : ℝ) : ℝ :=
  (2*x+1)*(92*x^3-6*x^2-14*x+3) + 4*k*(k+3*x)*(20*x^2+8*x-3)

def D (x k : ℝ) : ℝ :=
  x*(2*x+1)^2*(4*k^2-1)^2*L x k /
    (16*(x+1)*(2*x-1)^4*(4*k-2*x-1)*(4*k+6*x+1))

def F (x : ℝ) (k : ℕ) : ℝ := B x * W x k * (2*k+x) * H x

def G (x : ℝ) (k : ℕ) : ℝ := B x * W x k * D x k

def M (x : ℝ) : ℝ := x^4*(6*x-1)*(3/2-x)/(2*x-1)^4

def N (x : ℝ) : ℝ := -2*x^4/(2*x-1)^2

def u (x k : ℝ) : ℝ :=
  ((2*k+1/2-x)*(2*k+3/2-x)) / ((2*k+1/2+3*x)*(2*k+3/2+3*x)) *
    (((k+x+1/2)*(k+x-1/2)) / ((k+1/2)*(k+1+1/2)))^2

def v (x k : ℝ) : ℝ :=
  (-x-1/2)/(2*k-x-1/2) *
    ((3*x+1/2)*(3*x+3/2)*(3*x+5/2)) /
      ((2*k+3*x+1/2)*(2*k+3*x+3/2)*(2*k+3*x+5/2)) *
    (((k+x+1/2)*(k+x-1/2)) / ((x+1/2)*(x-1/2)))^2

def A (x : ℝ) : ℝ :=
  (4:ℝ)^(-x) * (Real.Gamma (x+1/2) / (Real.sqrt Real.pi * Real.Gamma (1+x)))^5

def p (x : ℝ) : ℝ := 20*x^2 + 8*x + 1

def C (x : ℝ) : ℝ := Real.cos (Real.pi*x) * A x

def U (t : ℝ) : ℝ := ∑' n : ℕ, (-1:ℝ)^n * p (n+t) * A (n+t)

def J (t : ℝ) : ℝ := ∑' k : ℕ, (2*k+t) * W t k

end Sun524

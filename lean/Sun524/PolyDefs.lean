import Sun524.Defs

/-! # Legendre polynomials normalized at one -/

noncomputable section
namespace Sun524

def leg : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | n+2, x => ((2*(n:ℝ)+3)*x*leg (n+1) x - ((n:ℝ)+1)*leg n x)/((n:ℝ)+2)

end Sun524

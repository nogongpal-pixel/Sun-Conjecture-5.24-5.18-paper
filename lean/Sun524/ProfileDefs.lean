import Sun524.WZDefs

/-! # The rescaled summands in the discrete Laplace approximation -/

noncomputable section
namespace Sun524

/-- The constant step on each interval with index `⌊a*x + y*√x⌋₊`, extended by
zero to the left of the first interval. -/
def profile (a x y : ℝ) : ℝ :=
  if 0 ≤ a*x + y*Real.sqrt x then Real.sqrt x * F x ⌊a*x + y*Real.sqrt x⌋₊ else 0

end Sun524

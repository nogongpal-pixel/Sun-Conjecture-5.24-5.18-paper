import Sun524.Defs

/-! # The exponential rate and its maximizer in Section 3 -/

noncomputable section
namespace Sun524
open Real

def alpha : ℝ := (√3 - 1)/2

/-- The real logarithm satisfies `log |x| = log x`, including at zero. -/
def rate (a : ℝ) : ℝ :=
  log 4 + 4*((1+a)*log (1+a)) - 4*(a*log a) -
    (1-2*a)*log (1-2*a) - (3+2*a)*log (3+2*a)

theorem alpha_pos : 0 < alpha := by
  have h : 1 < √(3:ℝ) := (lt_sqrt (by norm_num)).2 (by norm_num)
  unfold alpha
  linarith

theorem alpha_lt_half : alpha < 1/2 := by
  have h : √(3:ℝ) < 2 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold alpha
  linarith

theorem alpha_eq : 2*alpha*(1+alpha) = 1 := by
  unfold alpha
  nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem alpha_left : 1-2*alpha = 2*alpha^2 := by linarith [alpha_eq]

theorem alpha_right : 3+2*alpha = 2*(1+alpha)^2 := by linarith [alpha_eq]

end Sun524

import Manuscript.GIDefs
import Manuscript.Psi

/-! # The linear coefficient of the normalized Gauss moment

Removing the double pole replaces `Γ(t)` by `Γ(1+t)`. Euler reflection
gives the constant coefficient of this regular function, and logarithmic
differentiation gives the next one.
-/

noncomputable section
open Real Filter Topology
namespace Sun518.MS

private def logMoment (t : ℝ) :=
  2 * log (Gamma (t+1)) - log (Gamma (t+1/6)) - log (Gamma (t+5/6))

private theorem logMoment_deriv : HasDerivAt logMoment (log 432) 0 := by
  have hd (a : ℝ) (ha : 0 < a) :
      HasDerivAt (fun t => log (Gamma (t+a))) (psi a) 0 := by
    have h := (psi_deriv (0+a) (by simpa)).comp 0 ((hasDerivAt_id' 0).add_const a)
    rw [zero_add, mul_one] at h
    exact h
  rw [← psi_sixths]
  exact (((hd 1 one_pos).const_mul 2).sub (hd (1/6) (by norm_num))).sub (hd (5/6) (by norm_num))

private theorem exp_logMoment (t : ℝ) (ht : -1/6 < t) :
    exp (logMoment t) = Gamma (t+1)^2 / (Gamma (t+1/6)*Gamma (t+5/6)) := by
  rw [logMoment, exp_sub, exp_sub, two_mul, exp_add,
    exp_log (Gamma_pos_of_pos (by linarith : 0 < t+1)),
    exp_log (Gamma_pos_of_pos (by linarith : 0 < t+1/6)),
    exp_log (Gamma_pos_of_pos (by linarith : 0 < t+5/6)), div_div, sq]

private theorem exp_logMoment_zero : exp (logMoment 0) = 1/(2*π) := by
  rw [exp_logMoment 0 (by norm_num), zero_add, zero_add, zero_add, Gamma_one,
    show (5/6:ℝ) = 1-1/6 by norm_num, Gamma_mul_Gamma_one_sub,
    show π*(1/6) = π/6 by ring, sin_pi_div_six]
  ring

theorem GI_normalized_deriv :
    HasDerivAt (fun t => Gamma (t+1)^2 / (Gamma (t+1/6)*Gamma (t+5/6)))
      (log 432/(2*π)) 0 := by
  have hd := logMoment_deriv.exp
  rw [exp_logMoment_zero, one_div, inv_mul_eq_div] at hd
  exact hd.congr_of_eventuallyEq ((eventually_gt_nhds (by norm_num : (-1/6:ℝ) < 0)).mono
    fun t ht => (exp_logMoment t ht).symm)

theorem GI_small
    (he : ∀ t : ℝ, 0 < t → GI t = Gamma t ^ 2 / (Gamma (t+1/6)*Gamma (t+5/6))) :
    Tendsto (fun t => (t^2*GI t - 1/(2*π))/t) (𝓝[>] (0:ℝ)) (𝓝 (log 432/(2*π))) := by
  refine GI_normalized_deriv.tendsto_slope_zero_right.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  rw [zero_add, ← exp_logMoment 0 (by norm_num), exp_logMoment_zero, Gamma_add_one hp.ne',
    he t hp, mul_pow, mul_div_assoc, smul_eq_mul, inv_mul_eq_div]

end Sun518.MS

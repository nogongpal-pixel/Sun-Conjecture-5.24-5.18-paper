import Manuscript.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Absolute convergence of the improper integral of Section 4 -/
noncomputable section
open Filter Topology Set Asymptotics Real
open MeasureTheory
namespace Sun518.MS

private theorem F_abs (t h : ℝ) (ht : 0 < t) (hh : 64 ≤ h) :
    |F t (r h)| ≤ (∑' n : ℕ, u^n) * r h^t := by
  have hr := r_pos h hh
  have hs := summable_geometric_of_lt_one (by norm_num [u] : 0 ≤ u) (by norm_num [u])
  rw [← Real.norm_eq_abs, F]
  refine tsum_of_norm_bounded (hs.hasSum.mul_right _) (fun n => ?_)
  rw [Real.norm_of_nonneg (weight_pos ht.le hr n).le, w, rpow_add hr, rpow_natCast, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (by positivity)
    (b_le_one t ht.le n)).trans (pow_le_pow_left₀ hr.le (r_le_u h hh) n)) (by positivity)

private theorem exp_r (t h : ℝ) (ht : 0 < t) (hh : 64 ≤ h) :
    exp (t * L (p h)) * r h^t ≤ (1728:ℝ)^t * h^(-3*t) := by
  have hp := p_pos h hh
  have hr := r_pos h hh
  have h₀ : 0 < h := by linarith
  rw [L, mul_comm t, ← Real.rpow_def_of_pos (by positivity : 0 < p h/1728),
    ← Real.mul_rpow (by positivity) hr.le]
  rw [show -3*t = -(3*t) by ring, rpow_neg h₀.le, Real.rpow_mul h₀.le, Real.rpow_ofNat,
    ← div_eq_mul_inv, ← Real.div_rpow (by norm_num) (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ ht.le
  unfold p r
  field_simp
  nlinarith [show h^3 * h^3 ≤ (h+16)^3 * (h+256)^3 by gcongr <;> linarith]

def tailKernel (t h : ℝ) := exp (t*L (p h)) * lp h * M h * F t (r h)

private def tailC (t : ℝ) := 4 * (∑' n : ℕ, u^n) * (1728:ℝ)^t

theorem tail_bound (t h : ℝ) (ht : 0 < t) (hh : 64 ≤ h) :
    |tailKernel t h| ≤ tailC t * h^(-1-3*t) := by
  have h₀ : 0 < h := by linarith
  have hr := r_pos h hh
  have hM := M_pos h hh
  have hs : 0 ≤ ∑' n : ℕ, u^n := tsum_nonneg fun n => pow_nonneg (by norm_num [u]) _
  have hl : |lp h| ≤ 2/h := by
    rw [lp, abs_div, abs_of_pos (by positivity : 0 < h * (h+256))]
    field_simp
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [tailKernel, abs_mul, abs_mul, abs_mul, abs_of_pos hM, abs_of_pos (exp_pos _)]
  refine le_trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hl (exp_pos _).le)
    (M_le_two h hh) hM.le (by positivity)) (F_abs t h ht hh) (abs_nonneg _) (by positivity)) ?_
  rw [show -1-3*t = -1+(-3*t) by ring, rpow_add h₀, rpow_neg_one, tailC]
  convert mul_le_mul_of_nonneg_left (exp_r t h ht hh)
    (by positivity : 0 ≤ 4 * (∑' n : ℕ, u^n) / h) using 1 <;> ring

theorem tail_asym (t : ℝ) (ht : 0 < t) :
    tailKernel t =O[atTop] (fun h : ℝ => h^(-1-3*t)) := by
  apply IsBigO.of_bound (tailC t)
  filter_upwards [eventually_ge_atTop (64:ℝ)] with h hh
  simpa only [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (by linarith : 0 ≤ h) (-1-3*t))]
    using tail_bound t h ht hh

theorem tail_integrable (t : ℝ) (ht : 0 < t) :
    IntegrableOn (tailKernel t) (Ioi 64) := by
  have hc : ContinuousOn (tailKernel t) (Ioi 64) := by
    intro h hh
    have hh' : 64 ≤ h := le_of_lt hh
    exact ((((continuousAt_const.mul (((p_deriv h hh').continuousAt.div_const 1728).log
      (div_ne_zero (p_pos h hh').ne' (by norm_num)))).rexp).mul (lp_cont h hh')).mul
        (M_deriv h hh').continuousAt).continuousWithinAt.mul
      ((continuousOn_F_r t ht).mono Ioi_subset_Ici_self h hh)
  have hi := integrableOn_Ioi_rpow_of_lt (show -1-3*t < -1 by linarith) (by norm_num : (0:ℝ) < 64)
  refine (hi.const_mul (tailC t)).mono' (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  exact ae_restrict_of_forall_mem measurableSet_Ioi fun h hh => by
    simpa only [Real.norm_eq_abs] using tail_bound t h ht (le_of_lt hh)

theorem tail_limit (t : ℝ) (ht : 0 < t) :
    Tendsto (fun H => ∫ h in (64:ℝ)..H, tailKernel t h)
      atTop (𝓝 (∫ h in Ioi (64:ℝ), tailKernel t h)) :=
  intervalIntegral_tendsto_integral_Ioi 64 (tail_integrable t ht) tendsto_id

end Sun518.MS

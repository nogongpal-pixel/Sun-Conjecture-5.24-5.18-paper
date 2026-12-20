import Sun524.Weights
import Sun524.PeakDefs
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-! # The prefactor at the peak of the row

Log-convexity suffices for the half-step gamma quotient. The remaining
Stirling factors are evaluated along any sequence of indices with `k/x → alpha`.
-/

namespace Sun524
open Real Filter Topology

private theorem gamma_midpoint {x : ℝ} (hx : 0 < x) :
    Gamma (x+1/2) ≤ √x * Gamma x := by
  have h := Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hx (show 0 < x+1 by positivity)
    (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  rw [show 1/2*x+1/2*(x+1) = x+1/2 by ring, Gamma_add_one hx.ne',
    ← sqrt_eq_rpow, ← sqrt_eq_rpow, sqrt_mul hx.le, mul_left_comm,
    mul_self_sqrt (Gamma_pos_of_pos hx).le] at h
  exact h

/-- Squeeze the normalized quotient using the midpoint inequality twice. -/
theorem gamma_half_limit :
    Tendsto (fun x : ℝ => √x * Gamma (x+1/2) / Gamma (x+1)) atTop (𝓝 1) := by
  have hl : Tendsto (fun x : ℝ => √x / √(x+1/2)) atTop (𝓝 1) := by
    have h := ((tendsto_id.const_div_atTop (1/2:ℝ)).const_add 1).sqrt
    rw [add_zero, sqrt_one] at h
    have h' := h.inv₀ one_ne_zero
    rw [inv_one] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    change (√(1+1/2/x))⁻¹ = _
    rw [show 1+1/2/x = (x+1/2)/x by field_simp, sqrt_div (by positivity), inv_div]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have h := gamma_midpoint (show 0 < x+1/2 by positivity)
    rw [show x+1/2+1/2 = x+1 by ring] at h
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, mul_comm (Gamma (x+1/2))]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with x hx
    rw [div_le_one (by positivity), Gamma_add_one hx.ne']
    calc
      _ ≤ √x * (√x * Gamma x) := mul_le_mul_of_nonneg_left (gamma_midpoint hx) (by positivity)
      _ = _ := by rw [← mul_assoc, mul_self_sqrt hx.le]

private theorem kNorm_factor {x : ℝ} (hx : 1 < x) :
    kNorm x = 1 / (8 * π * √π) * (1 - 1/x) * ((2 + 1/x) / (2 - 1/x))^2 *
      (√x * Gamma (x+1/2) / Gamma (x+1))^5 := by
  have hx₀ : 0 < x := by linarith
  have hm : 2*x-1 ≠ 0 := by linarith
  have hm' : x*2-1 ≠ 0 := by linarith
  have hs : (√x)^6 = x^3 := by rw [show 6 = 2*3 by norm_num, pow_mul, sq_sqrt hx₀.le]
  unfold kNorm K H
  rw [show x-1/2 = (2*x-1)/2 by ring]
  field_simp
  rw [hs]
  ring1

theorem kNorm_limit : Tendsto kNorm atTop (𝓝 (1 / (8 * Real.pi * Real.sqrt Real.pi))) := by
  have hi : Tendsto (fun x : ℝ => 1/x) atTop (𝓝 0) := tendsto_id.const_div_atTop 1
  have hr := (hi.const_add 2).div (hi.const_sub 2) (by norm_num)
  have h := (((hi.const_sub 1).const_mul (1 / (8 * π * √π))).mul (hr.pow 2)).mul
    (gamma_half_limit.pow 5)
  simp only [add_zero, sub_zero, div_self (by norm_num : (2:ℝ) ≠ 0), one_pow, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  exact (kNorm_factor hx).symm

private theorem amp_constant :
    1 / (8 * π * √π) * ((1+2*alpha)/((1+alpha)^2 * alpha^2)) *
        ((√(2*π))^4 / (√(2*π))^4 * (√(2*π))⁻¹ / √(2*π)) =
      √3/(4*π^2*√π) := by
  have h₁ : 1+2*alpha = √3 := by unfold alpha; ring
  have h₂ : (1+alpha)^2 * alpha^2 = 1/4 := by
    rw [← mul_pow, show (1+alpha)*alpha = 1/2 by linarith [alpha_eq]]
    norm_num
  have h₃ : (√(2*π))⁻¹ / √(2*π) = (2*π)⁻¹ := by
    rw [div_eq_mul_inv, ← mul_inv, mul_self_sqrt (by positivity)]
  rw [h₁, h₂, div_self (by positivity), one_mul, h₃]
  field_simp
  ring1

/-- Evaluate the slowly varying factor when the scaled index approaches the maximum. -/
theorem amp_limit (hw : Tendsto weight atTop (𝓝 (Real.sqrt (2*Real.pi)))) (k : ℝ → ℕ)
    (hk : Tendsto (fun x => (k x:ℝ)/x) atTop (𝓝 alpha)) :
    Tendsto (fun x => amp x (k x)) atTop
      (𝓝 (Real.sqrt 3/(4*Real.pi^2*Real.sqrt Real.pi))) := by
  have ha := alpha_pos
  have grow (a b : ℝ) (h : 0 < a+b*alpha) :
      Tendsto (fun x => a*x + b*(k x:ℝ)) atTop atTop := by
    refine (((hk.const_mul b).const_add a).pos_mul_atTop h tendsto_id).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    change (a+b*((k x:ℝ)/x))*x = _
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hx.ne']
  have h₁ := hw.comp (grow 1 1 (by positivity))
  have h₂ := hw.comp (grow 0 1 (by positivity))
  have h₃ := (hw.comp (grow 1 (-2) (by linarith [alpha_lt_half]))).inv₀ (by positivity)
  have h₄ := hw.comp (grow 3 2 (by positivity))
  simp only [Function.comp_def, zero_mul, one_mul, zero_add, neg_mul, ← sub_eq_add_neg] at h₁ h₂ h₃
  have hweights := (((h₁.pow 4).div (h₂.pow 4) (by positivity)).mul h₃).div h₄ (by positivity)
  have hi : Tendsto (fun x : ℝ => 1/(2*x)) atTop (𝓝 0) :=
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)).const_div_atTop 1
  have hfactor := ((hk.const_mul 2).const_add 1).div
    ((((hk.const_add 1).sub hi).pow 2).mul ((hk.add hi).pow 2)) (by rw [sub_zero, add_zero]; positivity)
  have h := (kNorm_limit.mul hfactor).mul hweights
  rw [sub_zero, add_zero, amp_constant] at h
  refine h.congr' (Eventually.of_forall fun x => ?_)
  simp only [Pi.div_apply, Function.comp_apply, amp, invWeight, weight, inv_div]

end Sun524

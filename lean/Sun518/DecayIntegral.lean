import Sun518.Base

/-! # Integrating the uniform decay estimate -/

open Set intervalIntegral
namespace Sun518

theorem decay_integrable (H : ℝ) (hH : 64 ≤ H) :
    IntervalIntegrable (fun h => (h-63)^(-(3/2):ℝ)) MeasureTheory.volume 64 H := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hH]
  intro h hh
  exact ((continuousAt_id.sub continuousAt_const).rpow_const
    (Or.inl (by dsimp; linarith [hh.1]))).continuousWithinAt

theorem decay_integral (H : ℝ) (hH : 64 ≤ H) :
    (∫ h in (64:ℝ)..H, (h-63)^(-(3/2):ℝ)) ≤ 2 := by
  have he : EqOn (fun h : ℝ => (h-63)^(-(3/2):ℝ)) (base (1/4) 0) (uIcc 64 H) := by
    rw [uIcc_of_le hH]
    intro h hh
    have hp : 0 < h-63 := by linarith [hh.1]
    dsimp only
    rw [show -(3/2:ℝ) = -(2*(1/4)+0)-1 by norm_num,
      Real.rpow_sub_one hp.ne', Real.rpow_def_of_pos hp, mul_comm, base]
  rw [integral_congr he, base_integral _ _ _ (by norm_num) le_rfl hH,
    div_le_iff₀ (by norm_num)]
  linarith [Real.exp_pos (-(2*(1/4)+0)*Real.log (H-63))]

theorem norm_integral_le_decay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {H K : ℝ} (hH : 64 ≤ H) (hK : 0 ≤ K)
    (hf : IntervalIntegrable f MeasureTheory.volume 64 H)
    (hb : ∀ h : ℝ, 64 ≤ h → ‖f h‖ ≤ K * (h-63)^(-(3/2):ℝ)) :
    ‖∫ h in (64:ℝ)..H, f h‖ ≤ K * 2 := by
  refine (norm_integral_le_integral_norm hH).trans
    ((integral_mono_on hH hf.norm ((decay_integrable H hH).const_mul K)
      (fun h hh => hb h hh.1)).trans ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (decay_integral H hH) hK

end Sun518

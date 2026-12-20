import Manuscript.LogIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Small positive moments on the unit interval

For a prescribed error `ε`, bound the difference from the limiting value
by `ε + C*x`. Integration against the probability density `t*x^(t-1)`
then leaves an error of at most `ε + C*t`.
-/

noncomputable section
open Filter Topology Set Real intervalIntegral
open MeasureTheory (volume)
namespace Sun518.MS

variable (f : ℝ → ℝ) (c : ℝ) (hf : ContinuousOn f (Ioc 0 1))
  (hl : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 c))

include hf hl

private theorem extendF : ContinuousOn (Function.update f 0 c) (Icc 0 1) := by
  rw [continuousOn_update_iff, Icc_diff_left]
  exact ⟨hf, fun _ => hl.mono_left (nhdsWithin_mono _ Ioc_subset_Ioi_self)⟩

theorem small_integrable (t : ℝ) (ht : 0 < t) :
    IntervalIntegrable (fun x : ℝ => x^(t-1) * f x) volume 0 1 := by
  have he := extendF f c hf hl
  rw [← uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)] at he
  refine ((intervalIntegrable_rpow' (r := t-1) (by linarith)).mul_continuousOn he).congr_ae ?_
  rw [uIoc_of_le zero_le_one]
  exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun x hx =>
    congrArg (x^(t-1) * ·) (Function.update_of_ne hx.1.ne' c f)

private theorem small_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ioc (0:ℝ) 1, ‖f x - c‖ ≤ ε + C*x := by
  obtain ⟨δ, hδ, hd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hl ε hε
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((extendF f c hf hl).sub (continuousOn_const (c := c)))
  refine ⟨|M|/δ, by positivity, fun x hx => ?_⟩
  by_cases h : x < δ
  · have hεx := hd (show x ∈ Ioi 0 from hx.1) (by simpa [Real.dist_eq, abs_of_pos hx.1] using h)
    rw [dist_eq_norm] at hεx
    exact hεx.le.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) hx.1.le))
  · have hm := hM x ⟨hx.1.le,hx.2⟩
    rw [Function.update_of_ne hx.1.ne'] at hm
    have hcx := mul_le_mul_of_nonneg_left (le_of_not_gt h) (show 0 ≤ |M|/δ by positivity)
    rw [div_mul_cancel₀ _ hδ.ne'] at hcx
    exact hm.trans ((le_abs_self M).trans (hcx.trans (le_add_of_nonneg_left hε.le)))

private theorem small_error {ε C t : ℝ} (ht : 0 < t) (hC : 0 ≤ C)
    (h : ∀ x ∈ Ioc (0:ℝ) 1, ‖f x - c‖ ≤ ε + C*x) :
    ‖t * (∫ x in (0:ℝ)..1, x^(t-1) * f x) - c‖ ≤ ε + t*C := by
  have hp : IntervalIntegrable (fun x : ℝ => x^(t-1)) volume 0 1 :=
    intervalIntegrable_rpow' (by linarith)
  have hval : (∫ x in (0:ℝ)..1, x^(t-1)) = 1/t := by
    rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel,
      Real.one_rpow, Real.zero_rpow ht.ne', sub_zero]
  have he : ‖∫ x in (0:ℝ)..1, x^(t-1)*f x - x^(t-1)*c‖ ≤
      ∫ x in (0:ℝ)..1, x^(t-1)*ε + C := by
    refine norm_integral_le_of_norm_le zero_le_one (Eventually.of_forall fun x hx => ?_)
      ((hp.mul_const ε).add intervalIntegral.intervalIntegrable_const)
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _)]
    refine (mul_le_mul_of_nonneg_left (h x hx) (Real.rpow_nonneg hx.1.le _)).trans ?_
    rw [mul_add, mul_left_comm _ C x, Real.rpow_sub_one hx.1.ne', div_mul_cancel₀ _ hx.1.ne']
    exact add_le_add le_rfl (mul_le_of_le_one_right hC (Real.rpow_le_one hx.1.le hx.2 ht.le))
  rw [integral_sub (small_integrable f c hf hl t ht) (hp.mul_const c),
    integral_add (hp.mul_const ε) intervalIntegral.intervalIntegrable_const,
    integral_mul_const, integral_mul_const, hval, integral_const, sub_zero, one_smul] at he
  have htc (a : ℝ) : t * (1/t * a) = a := by field_simp
  rw [← htc c, ← mul_sub, norm_mul, Real.norm_of_nonneg ht.le, ← htc ε, ← mul_add]
  exact mul_le_mul_of_nonneg_left he ht.le

theorem small_moment : Tendsto (fun t => t * (∫ x in (0:ℝ)..1, x^(t-1)*f x))
    (𝓝[>] (0:ℝ)) (𝓝 c) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨C, hC, h⟩ := small_bound f c hf hl (ε/2) (by positivity)
  have hz : Tendsto (fun t => ε/2 + t*C) (𝓝[>] (0:ℝ)) (𝓝 (ε/2)) := by
    simpa using (((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).mul_const C).const_add (ε/2))
  filter_upwards [self_mem_nhdsWithin,
    hz.eventually (gt_mem_nhds (show ε/2 < ε by linarith))] with t ht he
  simpa only [dist_eq_norm] using lt_of_le_of_lt (small_error f c hf hl ht hC h) he

omit hf hl in
theorem small_log (t : ℝ) (ht : 0 < t) :
    IntervalIntegrable (fun x : ℝ => x^(t-1) * Real.log x) volume 0 1 ∧
    (∫ x in (0:ℝ)..1, x^(t-1) * Real.log x) = -1/t^2 := by
  have hg := log_moment ht 1
  norm_num [Nat.factorial] at hg
  let g := fun q => density t q * L q
  have he : EqOn (fun x : ℝ => x^(t-1)*Real.log x) (fun x => 1728*g (1728*x))
      (uIcc 0 1) := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    rcases hx.1.eq_or_lt with rfl | hp
    · simp [g, L]
    · simp only [g, density, L, mul_div_cancel_left₀ x (by norm_num : (1728:ℝ) ≠ 0),
        Real.rpow_sub_one hp.ne', Real.rpow_def_of_pos hp, mul_comm (log x) t]
      field_simp
  have hc : IntervalIntegrable (fun x => g (1728*x)) volume 0 1 := by
    simpa using hg.1.comp_mul_left (c := 1728)
  refine ⟨IntervalIntegrable.congr (he.symm.mono uIoc_subset_uIcc) (hc.const_mul 1728), ?_⟩
  rw [integral_congr he, integral_const_mul, integral_comp_mul_left g (by norm_num),
    mul_zero, mul_one, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
  exact hg.2

end Sun518.MS

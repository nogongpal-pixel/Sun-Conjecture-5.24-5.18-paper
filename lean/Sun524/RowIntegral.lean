import Sun524.ProfileDefs
import Sun524.Transformation
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor

/-! # Integrating the rescaled row

On each mesh interval of length `1 / √x`, the rescaled profile integrates to
the corresponding summand. A uniform integrable bound and pointwise
convergence to the Gaussian therefore imply the limiting row identity.
-/

namespace Sun524

open Filter Set MeasureTheory
open scoped Topology

/-- At the positive half-integers the row terminates. Elsewhere the gamma
quotient limit gives a summable tail. -/
theorem summable_row_of_pos (x : ℝ) (hx : 0 < x) : Summable (F x) := by
  by_cases h : ∀ m : ℕ, x ≠ (m : ℝ) + 1/2
  · exact summable_F_of_limit x _ (poch_limit x hx h)
  push_neg at h
  obtain ⟨m, hm⟩ := h
  refine summable_of_ne_finset_zero (s := Finset.range (m+1)) fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hz : poch (1/2 - x) (2*k) = 0 := by
    unfold poch
    apply Finset.prod_eq_zero (Finset.mem_range.mpr (show m < 2*k by omega))
    linarith
  simp only [F, W, hz, zero_div, zero_mul, mul_zero]

private noncomputable def step (f : ℕ → ℝ) (z : ℝ) : ℝ :=
  if 0 ≤ z then f ⌊z⌋₊ else 0

private theorem step_eq (f : ℕ → ℝ) (z : ℝ) :
    step f z = ∑' k : ℕ, (Ico (k : ℝ) (k+1)).indicator (fun _ => f k) z := by
  rw [tsum_eq_single ⌊z⌋₊]
  · by_cases hz : 0 ≤ z
    · rw [step, if_pos hz, indicator_of_mem (mem_Ico.mpr
        ⟨Nat.floor_le hz, Nat.lt_floor_add_one z⟩)]
    · rw [step, if_neg hz, indicator_of_notMem]
      exact fun h => hz ((Nat.cast_nonneg _).trans h.1)
  · intro k hk
    apply indicator_of_notMem
    intro h
    exact hk ((Nat.floor_eq_iff ((Nat.cast_nonneg k).trans h.1)).mpr h).symm

private theorem integral_step (f : ℕ → ℝ) (hf : Summable f) :
    (∫ z : ℝ, step f z) = ∑' k, f k := by
  let g (k : ℕ) : ℝ → ℝ := (Ico (k : ℝ) (k+1)).indicator (fun _ => f k)
  have hi (k : ℕ) : Integrable (g k) := by
    apply (integrable_indicator_iff measurableSet_Ico).2
    exact integrableOn_const (by rw [Real.volume_Ico]; finiteness)
  have he (k : ℕ) (c : ℝ) :
      (∫ z : ℝ, (Ico (k : ℝ) (k+1)).indicator (fun _ => c) z) = c := by
    rw [integral_indicator_const c measurableSet_Ico,
      Real.volume_real_Ico_of_le (by linarith), add_sub_cancel_left, one_smul]
  have hs : Summable (fun k => ∫ z, ‖g k z‖) := by
    simp_rw [g, norm_indicator_eq_indicator_norm, he]
    exact hf.norm
  simp_rw [step_eq]
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  exact tsum_congr fun k => he k (f k)

/-- Translation and dilation turn the unit steps into the Laplace mesh,
preserving the integral thanks to the factor `√x` in the profile. -/
theorem integral_row (a x : ℝ) (hx : 0 < x) (hf : Summable (F x)) :
    (∫ y : ℝ, profile a x y) = T x := by
  have he (y : ℝ) :
      profile a x y = Real.sqrt x * step (F x) (a*x + y * Real.sqrt x) := by
    simp only [profile, step, mul_ite, mul_zero]
  simp_rw [he]
  rw [integral_const_mul,
    Measure.integral_comp_mul_right (fun z => step (F x) (a*x + z)) (Real.sqrt x),
    integral_add_left_eq_self (step (F x)) (a*x), integral_step _ hf, smul_eq_mul,
    abs_of_pos (by positivity), ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rfl

theorem measurable_profile (a x : ℝ) : Measurable (profile a x) := by
  have hm : Measurable (fun y : ℝ => a*x + y*Real.sqrt x) := by fun_prop
  exact Measurable.ite (measurableSet_le measurable_const hm)
    (measurable_const.mul ((measurable_of_countable (F x)).comp hm.nat_floor))
    measurable_const

private theorem integral_peak :
    (∫ y : ℝ, Real.sqrt 3 / (4 * Real.pi^2 * Real.sqrt Real.pi) *
      Real.exp (-12*y^2)) = 1 / (8 * Real.pi^2) := by
  have h : Real.sqrt 12 = 2 * Real.sqrt 3 := by
    rw [show (12 : ℝ) = 2^2 * 3 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  rw [integral_const_mul, integral_gaussian, Real.sqrt_div Real.pi_pos.le, h]
  field_simp
  ring

/-- Dominated convergence for the rescaled step functions. Only the pointwise
Gaussian limit and a uniform integrable majorant remain as hypotheses. -/
theorem row_limit_of_profile (a : ℝ)
    (hb : ∃ K : ℝ, ∀ᶠ x in atTop, ∀ y, |profile a x y| ≤ K / (1 + y^2))
    (hp : ∀ y, Tendsto (fun x => profile a x y) atTop
      (𝓝 (Real.sqrt 3 / (4 * Real.pi^2 * Real.sqrt Real.pi) * Real.exp (-12*y^2)))) :
    RowLimit := by
  obtain ⟨K, hK⟩ := hb
  have hi : Integrable (fun y : ℝ => K / (1 + y^2)) := by
    simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul K
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := profile a) (f := fun y => Real.sqrt 3 / (4 * Real.pi^2 * Real.sqrt Real.pi) *
      Real.exp (-12*y^2)) (fun y => K / (1 + y^2))
    (Eventually.of_forall fun x => (measurable_profile a x).aestronglyMeasurable)
    (hK.mono fun x hx => Eventually.of_forall fun y => by
      simpa only [Real.norm_eq_abs] using hx y)
    hi (Eventually.of_forall hp)
  rw [integral_peak] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  exact integral_row a x hx (summable_row_of_pos x hx)

end Sun524

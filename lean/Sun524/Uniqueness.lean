import Sun524.Defs
import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.Complex.Liouville

/-! # Uniqueness for an antiperiodic entire function

With `p = exp(πiz)` and `q = p²`, the periodic product `p f` descends to a
function of `q`. The assumed growth implies that `q p f` tends to zero as
`im z` tends to infinity. Exponential decay for periodic functions then
makes the singularity of `p f` at `q = 0` removable. Applying this argument
to the reflected function gives an inversion relation, and Liouville's
theorem applied to a divided difference makes the descended function affine.
-/

noncomputable section
open Complex Filter Function Function.Periodic
open scoped Real Topology

namespace Sun524
namespace Cosine

local notation "I∞" => comap Complex.im atTop

private def wave (z : ℂ) : ℂ := exp (π * z * I)

private def growth (f : ℂ → ℂ) : Prop :=
  ∃ (C : ℝ) (N : ℕ), ∀ z : ℂ,
    ‖f z‖ ≤ C * (1 + |z.im|) ^ N * Real.exp (2 * π * |z.im|)

private def liftQ (f : ℂ → ℂ) := cuspFunction 1 (wave * f)

private theorem wave_anti : Antiperiodic wave 1 := by
  intro z
  rw [wave, wave, mul_add, mul_one, add_mul, exp_add, exp_pi_mul_I, mul_neg_one]

private theorem wave_sq (z : ℂ) : qParam 1 z = wave z ^ 2 := by
  rw [qParam, ofReal_one, div_one, wave, sq, ← exp_add]
  congr 1
  ring

private theorem wave_neg (z : ℂ) : wave (-z) = (wave z)⁻¹ := by
  rw [wave, wave, mul_neg, neg_mul, exp_neg]

private theorem wave_hol : Differentiable ℂ wave := by
  unfold wave
  fun_prop

private theorem global_growth {f : ℂ → ℂ} (hp : Antiperiodic f 1)
    (hg : ∃ (C : ℝ) (N : ℕ), ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 →
      ‖f z‖ ≤ C * (1 + |z.im|) ^ N * Real.exp (2 * π * |z.im|)) : growth f := by
  obtain ⟨C, N, h⟩ := hg
  refine ⟨C, N, fun z => ?_⟩
  have hnorm : Periodic (fun w => ‖f w‖) 1 := fun w => by simp only [hp w, norm_neg]
  let w := z - ⌊z.re⌋ * (1 : ℂ) + 1
  have hre : w.re = z.re - ⌊z.re⌋ + 1 := by simp [w]
  have him : w.im = z.im := by simp [w]
  have he : ‖f w‖ = ‖f z‖ := (hnorm _).trans (hnorm.sub_int_mul_eq ⌊z.re⌋)
  rw [← he, ← him]
  exact h w (by linarith [Int.floor_le z.re]) (by linarith [Int.lt_floor_add_one z.re])

private theorem cubic_decay {f : ℂ → ℂ} (hg : growth f) :
    ZeroAtFilter I∞ (qParam 1 * (wave * f)) := by
  obtain ⟨C, N, h⟩ := hg
  have ht : Tendsto Complex.im I∞ atTop := tendsto_comap
  have hl := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp
    (ht.const_mul_atTop Real.pi_pos)).const_mul |C|
  rw [mul_zero] at hl
  refine squeeze_zero_norm' ?_ hl
  filter_upwards [ht.eventually (eventually_ge_atTop (1 : ℝ))] with z hz
  have hz0 : 0 ≤ z.im := by linarith
  have hg := h z
  rw [abs_of_nonneg hz0] at hg
  have hnorm : ‖wave z‖ = Real.exp (-(π * z.im)) := by
    simp [wave, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  simp only [comp_apply, Pi.mul_apply, norm_mul, norm_qParam, hnorm, div_one]
  have hπ : 1 + z.im ≤ π * z.im := by
    linarith [mul_le_mul_of_nonneg_right Real.two_le_pi hz0]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg
    (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
  rw [show -2 * π * z.im = -(2 * π * z.im) by ring, Real.exp_neg]
  calc
    _ = C * ((1 + z.im) ^ N * Real.exp (-(π * z.im))) := by field_simp
    _ ≤ _ := by gcongr; exact le_abs_self _

-- Exponential decay of q p f cancels the extra factor q in its norm.
private theorem upper_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hp : Antiperiodic f 1) (hg : growth f) :
    BoundedAtFilter I∞ (wave * f) := by
  have hper : Periodic (qParam 1 * (wave * f)) ((1 : ℝ) : ℂ) := by
    intro z
    simp only [Pi.mul_apply, ofReal_one, wave_sq, wave_anti _, hp _, neg_sq, neg_mul_neg]
  have hd := (differentiable_qParam (h := 1)).mul (wave_hol.mul hf)
  obtain ⟨C, hC⟩ := (exp_decay_of_zero_at_inf (by norm_num) hper
    (.of_forall hd) (cubic_decay hg)).bound
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hC] with z hz
  simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hz
  rw [norm_qParam, mul_comm C] at hz
  simpa only [Pi.mul_apply, norm_mul, Pi.one_apply, norm_one, mul_one] using
    (le_of_mul_le_mul_left hz (Real.exp_pos _))

private theorem liftQ_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hp : Antiperiodic f 1) (hg : growth f) : Differentiable ℂ (liftQ f) := by
  have hper : Periodic (wave * f) ((1 : ℝ) : ℂ) := by simpa using wave_anti.mul hp
  have hd := wave_hol.mul hf
  intro q
  rcases eq_or_ne q 0 with hq | hq
  · subst q
    exact differentiableAt_cuspFunction_zero (by norm_num) hper (.of_forall hd)
      (upper_bound hf hp hg)
  rw [← qParam_right_inv (by norm_num : (1 : ℝ) ≠ 0) hq]
  exact differentiableAt_cuspFunction (by norm_num) hper (hd _)

private theorem liftQ_eval {f : ℂ → ℂ} (hp : Antiperiodic f 1) (z : ℂ) :
    liftQ f (qParam 1 z) = wave z * f z := by
  exact eq_cuspFunction (by norm_num : (1 : ℝ) ≠ 0)
    (by simpa using wave_anti.mul hp) z

private theorem invert {f : ℂ → ℂ} (hp : Antiperiodic f 1)
    (hm : Antiperiodic (fun z => f (-z)) 1) (q : ℂ) (hq : q ≠ 0) :
    liftQ f q = q * liftQ (fun z => f (-z)) q⁻¹ := by
  let z := invQParam 1 q
  have hz : qParam 1 z = q := qParam_right_inv (by norm_num) hq
  have hn : qParam 1 (-z) = q⁻¹ := by rw [← hz, wave_sq, wave_neg, inv_pow, wave_sq]
  rw [← hn, ← hz, liftQ_eval hp, liftQ_eval hm, wave_sq, wave_neg, neg_neg]
  have hne : wave z ≠ 0 := exp_ne_zero _
  field_simp

-- For q ≠ 0, the divided difference is G(1/q) - F(0)/q, which tends to G(0).
private theorem affine (F G : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hG : Differentiable ℂ G) (h : ∀ q : ℂ, q ≠ 0 → F q = q * G q⁻¹) (q : ℂ) :
    F q = F 0 + q * G 0 := by
  have hd : Differentiable ℂ (dslope F 0) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr hF.differentiableOn)
  have ht : Tendsto (dslope F 0) (cocompact ℂ) (𝓝 (G 0)) := by
    rw [← Metric.cobounded_eq_cocompact]
    have hi := tendsto_inv₀_cobounded (α := ℂ)
    have hl := ((hG.continuous.continuousAt.tendsto.comp hi).sub (hi.mul_const (F 0)))
    rw [zero_mul, sub_zero] at hl
    refine hl.congr' ?_
    filter_upwards [Bornology.eventually_ne_cobounded (0 : ℂ)] with w hw
    rw [dslope_of_ne _ hw, slope_def_module, smul_eq_mul, sub_zero, h w hw,
      mul_sub, inv_mul_cancel_left₀ hw, comp_apply]
  have he := sub_smul_dslope F 0 q
  rw [hd.eq_const_of_tendsto_cocompact ht, const_apply, sub_zero, smul_eq_mul] at he
  linear_combination -he

private theorem two_terms {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hp : Antiperiodic f 1) (hg : growth f) :
    ∃ a b : ℂ, ∀ z : ℂ, wave z * f z = a + wave z ^ 2 * b := by
  have hm : Antiperiodic (fun z => f (-z)) 1 := by simpa using hp.const_sub 0
  have hr : Differentiable ℂ (fun z => f (-z)) := hf.comp differentiable_id.neg
  have hl : growth (fun z => f (-z)) := by
    obtain ⟨C, N, h⟩ := hg
    exact ⟨C, N, fun z => by simpa using h (-z)⟩
  refine ⟨liftQ f 0, liftQ (fun z => f (-z)) 0, fun z => ?_⟩
  have h := affine _ _ (liftQ_entire hf hp hg) (liftQ_entire hr hm hl)
    (invert hp hm) (qParam 1 z)
  rwa [liftQ_eval hp, wave_sq] at h

end Cosine
open Cosine

/-- Only the two fundamental exponential terms can occur. The zero at one
half forces their coefficients to coincide. -/
theorem cos_unique (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hp : ∀ z : ℂ, f (z + 1) = -f z) (hh : f (1 / 2) = 0)
    (hg : ∃ (C : ℝ) (N : ℕ), ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 →
      ‖f z‖ ≤ C * (1 + |z.im|) ^ N * Real.exp (2 * π * |z.im|)) (z : ℂ) :
    f z = f 0 * Complex.cos (π * z) := by
  obtain ⟨a, b, h⟩ := two_terms hf hp (global_growth hp hg)
  have hab := h (1 / 2)
  rw [hh, mul_zero, ← wave_sq, qParam, ofReal_one, div_one,
    show 2 * (π : ℂ) * I * (1 / 2) = π * I by ring, exp_pi_mul_I] at hab
  have he : a = b := by linear_combination -hab
  subst a
  have hzero : f 0 = b + b := by simpa [wave] using h 0
  have hne : wave z ≠ 0 := exp_ne_zero _
  apply mul_left_cancel₀ hne
  rw [h, hzero, Complex.cos, neg_mul, exp_neg]
  change b + wave z ^ 2 * b = wave z * ((b + b) * ((wave z + (wave z)⁻¹) / 2))
  field_simp
  ring

end Sun524

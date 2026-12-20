import Manuscript.LogDefs
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # Logarithmic moments by a change of variables to Euler’s Gamma integral -/
noncomputable section
open Real Filter Topology Asymptotics MeasureTheory Set
namespace Sun518.MS

/-- Substitution by the logarithm reduces the entire moment integral to Gamma. -/
theorem log_moment {t : ℝ} (ht : 0 < t) (j : ℕ) :
    IntervalIntegrable (fun q => density t q * (L q^j / j.factorial)) volume 0 1728 ∧
    (∫ q in (0:ℝ)..1728, density t q * (L q^j / j.factorial)) = (-1:ℝ)^j/t^(j+1) := by
  let f (x : ℝ) := 1728 * exp (-x/t)
  have hf (x : ℝ) : 0 < f x := by unfold f; positivity
  have hl (x : ℝ) : L (f x) = -x/t := by simp [L, f]
  have hi : InjOn f (Ioi 0) := fun x _ y _ e =>
    neg_injective ((div_left_inj' ht.ne').mp ((hl x).symm.trans ((congrArg L e).trans (hl y))))
  have hder : ∀ x ∈ Ioi 0, HasDerivWithinAt f (-(f x/t)) (Ioi 0) x := by
    intro x _
    convert ((((hasDerivAt_id' x).neg.div_const t).exp).const_mul 1728).hasDerivWithinAt using 1
    simp only [f, Pi.neg_apply]
    ring
  have him : f '' Ioi 0 = Ioo 0 1728 := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hf x, by
        have h := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos (mem_Ioi.mp hx)) ht)
        unfold f
        linarith⟩
    · intro hq
      have hq' : 0 < q := hq.1
      have hn : L q < 0 := log_neg (by positivity) (by linarith [hq.2])
      refine ⟨-(L q*t), neg_pos.mpr (mul_neg_of_neg_of_pos hn ht), ?_⟩
      simp [f, L, mul_div_cancel_right₀ _ ht.ne', Real.exp_log (by positivity : 0 < q/1728)]; ring
  let c := (-1:ℝ)^j / (t^(j+1)*j.factorial)
  have hm : (fun x => |-(f x/t)| • (density t (f x) * (L (f x)^j / j.factorial))) =
      fun x => c * (exp (-x) * x^j) := by
    ext x
    rw [smul_eq_mul, density, hl, abs_neg, abs_of_pos (div_pos (hf x) ht),
      show t * (-x / t) = -x by field_simp]
    simp only [c, div_pow, neg_eq_neg_one_mul x, mul_pow, pow_succ t]
    field_simp [(hf x).ne']
  have hg := GammaIntegral_convergent (show 0 < (j:ℝ)+1 by positivity)
  have hΓ := Gamma_nat_eq_factorial j
  rw [Gamma_eq_integral (by positivity : 0 < (j : ℝ)+1)] at hΓ
  simp only [add_sub_cancel_right, rpow_natCast] at hg hΓ
  have hpos : (0:ℝ) ≤ 1728 := by norm_num
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpos,
    integrableOn_Ioc_iff_integrableOn_Ioo, intervalIntegral.integral_of_le hpos,
    integral_Ioc_eq_integral_Ioo, ← him,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hder hi,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hder hi, hm,
    MeasureTheory.integral_const_mul, hΓ]
  exact ⟨Integrable.const_mul hg c, by unfold c; field_simp⟩

theorem density_upper {t q : ℝ} (ht : 0 < t) (hq : 0 < q) (hq' : q ≤ 1728) :
    |density t q| ≤ 1 / q := by
  exact (abs_of_pos (show 0 < density t q from div_pos (exp_pos _) hq)).trans_le
    (div_le_div_of_nonneg_right (exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos ht.le
        (log_nonpos (by positivity) (by linarith : q/1728 ≤ 1)))) hq.le)

theorem subinterval {a b : ℝ} {f : ℝ → ℝ} (h : IntervalIntegrable f volume 0 1728)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1728) : IntervalIntegrable f volume a b :=
  h.mono_set (by simpa only [uIcc_of_le hab, uIcc_of_le (by norm_num : (0:ℝ) ≤ 1728)]
    using Icc_subset_Icc ha hb)

end Sun518.MS

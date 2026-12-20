import Manuscript.LogDelta
import Sun524.KLimit
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Probability.Distributions.Beta

/-!
# The real large-shift estimate in Section 7

A uniform cubic Taylor remainder after the square-root substitution controls
the upper half of the interval. The lower half contributes an exponentially
small error. Neither estimate uses the evaluation of the Mellin integral.
-/

noncomputable section
open Real Filter Topology Set Asymptotics intervalIntegral
open ProbabilityTheory (beta)
namespace Sun518.MS

def oddDelta (s : ℝ) := H ((1+s)/2)^2 - H ((1-s)/2)^2

def deltaCoefficient := deriv oddDelta 0

private theorem oddDelta_analytic (s : ℝ) (hs : s ∈ Icc 0 (3/4:ℝ)) :
    AnalyticAt ℝ oddDelta s :=
  (((H_analytic ((1+s)/2) (abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)).comp (f := fun y : ℝ => (1+y)/2)
    (show AnalyticAt ℝ (fun y : ℝ => (1+y)/2) s by fun_prop (disch := norm_num))).fun_pow 2).sub
    (((H_analytic ((1-s)/2) (abs_lt.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩)).comp (f := fun y : ℝ => (1-y)/2)
      (show AnalyticAt ℝ (fun y : ℝ => (1-y)/2) s by fun_prop (disch := norm_num))).fun_pow 2)


private theorem odd_second : iteratedDeriv 2 oddDelta 0 = 0 := by
  have h := iteratedDeriv_comp_neg 2 oddDelta 0
  rw [show (fun x => oddDelta (-x)) = -oddDelta by ext; simp [oddDelta, sub_eq_add_neg, add_comm],
    iteratedDeriv_neg, neg_sq, one_pow, one_smul, neg_zero] at h
  linarith

private theorem odd_taylor (s : ℝ) :
    taylorWithinEval oddDelta 2 (Icc 0 (3/4:ℝ)) 0 s = deltaCoefficient * s := by
  have h (k : ℕ) := iteratedDerivWithin_eq_iteratedDeriv (n := k)
    (uniqueDiffOn_Icc (show (0:ℝ) < 3/4 by norm_num))
    (oddDelta_analytic 0 (by norm_num)).contDiffAt (by norm_num)
  norm_num [taylor_within_apply, Finset.sum_range_succ, h, odd_second, deltaCoefficient,
    show oddDelta 0 = 0 by simp [oddDelta], mul_comm]

/-- The odd Taylor remainder is uniformly cubic on the entire upper half
of the Mellin integration interval. -/
theorem delta_cubic :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ Icc (1/2:ℝ) 1,
      ‖delta q - deltaCoefficient * √(1-q)‖ ≤ C * (1-q)^(3/2:ℝ) := by
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (n := 2)
    (show (0:ℝ) ≤ 3/4 by norm_num)
    (f := oddDelta) (fun s hs => (oddDelta_analytic s hs).contDiffAt.contDiffWithinAt)
  refine ⟨|C|, abs_nonneg _, fun q hq => ?_⟩
  have h := hC (√(1-q)) ⟨sqrt_nonneg _, sqrt_le_iff.mpr ⟨by norm_num, by linarith [hq.1]⟩⟩
  have he : oddDelta (√(1-q)) = delta q := by
    simp only [delta, G, Z, v, oddDelta, show 1-(1-√(1-q))/2 = (1+√(1-q))/2 by ring]
  rw [he, odd_taylor, sub_zero, sqrt_eq_rpow, ← rpow_mul_natCast (sub_nonneg.mpr hq.2),
    show 1/2 * (↑(2+1:ℕ) : ℝ) = 3/2 by norm_num, ← sqrt_eq_rpow] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (rpow_nonneg (sub_nonneg.mpr hq.2) _))

private theorem moment_beta (t y : ℝ) (ht : 0 < t) (hy : 0 < y) :
    (∫ q in (0:ℝ)..1, q^(t-1) * (1-q)^(y-1)) = beta t y := by
  apply Complex.ofReal_injective
  rw [beta, ← integral_ofReal, Complex.ofReal_div, Complex.ofReal_mul,
    ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, Complex.ofReal_add,
    ← Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa) (by simpa), Complex.betaIntegral]
  refine integral_congr fun q hq => ?_
  rw [uIcc_of_le zero_le_one] at hq
  simp only [Complex.ofReal_mul, Complex.ofReal_cpow hq.1,
    Complex.ofReal_cpow (sub_nonneg.mpr hq.2), Complex.ofReal_sub, Complex.ofReal_one]

private theorem shift_ratio (b : ℝ) : Tendsto (fun t : ℝ => t/(t+b)) atTop (𝓝 1) := by
  have h := (tendsto_id.const_div_atTop b).const_add 1
  rw [add_zero] at h
  have hi := h.inv₀ one_ne_zero
  rw [inv_one] at hi
  exact hi.congr' ((eventually_gt_atTop 0).mono fun t ht => by
    rw [id_eq, show 1+b/t = (t+b)/t by field_simp, inv_div])

/-- The real half-step gamma quotient gives the beta-function limit in Section 7. -/
theorem beta_three_half_limit :
    Tendsto (fun t : ℝ => t^(3/2:ℝ) * beta t (3/2)) atTop (𝓝 (Gamma (3/2))) := by
  have hg := Sun524.gamma_half_limit.comp
    (tendsto_atTop_add_const_right atTop (1/2:ℝ) tendsto_id)
  have h := (((shift_ratio (1/2)).sqrt).mul hg).mul_const (Gamma (3/2))
  rw [sqrt_one, one_mul, one_mul] at h
  refine h.congr' ((eventually_gt_atTop 0).mono fun t ht => ?_)
  dsimp only [Function.comp_apply, id_eq, beta]
  rw [sqrt_div ht.le, show t+1/2+1/2 = t+1 by ring, show t+1/2+1 = t+3/2 by ring,
    Gamma_add_one ht.ne', show t^(3/2:ℝ) = √t*t by
      rw [sqrt_eq_rpow, ← rpow_add_one ht.ne', show (1:ℝ)/2+1 = 3/2 by norm_num]]
  field_simp

theorem beta_five_half_limit :
    Tendsto (fun t : ℝ => t^(5/2:ℝ) * beta t (5/2)) atTop (𝓝 (Gamma (5/2))) := by
  have h := (beta_three_half_limit.mul (shift_ratio (3/2))).const_mul (3/2)
  rw [mul_one, ← Gamma_add_one (by norm_num : (3:ℝ)/2 ≠ 0),
    show (3:ℝ)/2+1 = 5/2 by norm_num] at h
  refine h.congr' ((eventually_gt_atTop 0).mono fun t ht => ?_)
  simp only [beta, show (5:ℝ)/2 = 3/2+1 by norm_num, ← add_assoc t (3/2) 1,
    Gamma_add_one (by norm_num : (3:ℝ)/2 ≠ 0), Gamma_add_one (by positivity : t+3/2 ≠ 0),
    rpow_add_one ht.ne']
  field_simp

private def rem (q : ℝ) := delta q - deltaCoefficient * √(1-q)

private theorem rem_integrable : IntervalIntegrable rem MeasureTheory.volume 0 1 :=
  (show IntervalIntegrable delta MeasureTheory.volume 0 1 by
    simpa using delta_integrable 1 zero_lt_one).sub
      (((show Continuous (fun q : ℝ => √(1-q)) by fun_prop).intervalIntegrable _ _).const_mul _)

private theorem pow_integrable {t y : ℝ} (ht : 1 ≤ t) (hy : 0 ≤ y) :
    IntervalIntegrable (fun q => q^(t-1) * (1-q)^y) MeasureTheory.volume 0 1 :=
  ((continuous_id'.rpow_const (fun _ => Or.inr (sub_nonneg.mpr ht))).mul
    ((continuous_const.sub continuous_id').rpow_const (fun _ => Or.inr hy))).intervalIntegrable _ _

private theorem rem_integral (t : ℝ) (ht : 1 ≤ t) :
    I rem t = I delta t - deltaCoefficient * beta t (3/2) := by
  have hp := zero_lt_one.trans_le ht
  rw [← moment_beta _ _ hp (by norm_num), show (3:ℝ)/2-1 = 1/2 by norm_num,
    ← integral_const_mul, I, I, ← integral_sub (delta_integrable t hp)
      ((pow_integrable ht (by norm_num : (0:ℝ) ≤ 1/2)).const_mul _)]
  exact integral_congr fun q _ => by rw [rem, sqrt_eq_rpow, mul_sub, mul_left_comm deltaCoefficient]

/-- Below one half the weight is exponentially small. Above one half the
cubic remainder is dominated by the beta kernel with second index 5/2. -/
theorem mellin_error_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t →
      ‖I delta t - deltaCoefficient * beta t (3/2)‖ ≤
        (1/2:ℝ)^(t-1) * (∫ q in (0:ℝ)..1, ‖delta q - deltaCoefficient * √(1-q)‖) +
        C * beta t (5/2) := by
  obtain ⟨C, hC, he⟩ := delta_cubic
  refine ⟨C,hC,fun t ht => ?_⟩
  have h₁ := rem_integrable.norm.const_mul ((1/2:ℝ)^(t-1))
  have h₂ := (pow_integrable ht (by norm_num : (0:ℝ) ≤ 3/2)).const_mul C
  erw [← rem_integral t ht, ← moment_beta _ _ (zero_lt_one.trans_le ht) (by norm_num),
    show (5:ℝ)/2-1 = 3/2 by norm_num, ← integral_const_mul, ← integral_const_mul, I,
    ← integral_add h₁ h₂]

  refine norm_integral_le_of_norm_le zero_le_one (Eventually.of_forall fun q hq => ?_) (h₁.add h₂)
  rw [norm_mul, norm_of_nonneg (rpow_nonneg hq.1.le _), mul_left_comm C]
  exact (le_total q (1/2)).elim
    (fun h => le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
      (rpow_le_rpow hq.1.le h (sub_nonneg.mpr ht)) (norm_nonneg _))
        (mul_nonneg (rpow_nonneg hq.1.le _) (mul_nonneg hC
          (rpow_nonneg (sub_nonneg.mpr hq.2) _))))
    (fun h => le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left
      (he q ⟨h, hq.2⟩) (rpow_nonneg hq.1.le _)))

private theorem beta_five_half_bound :
    (fun t : ℝ => beta t (5/2)) =O[atTop] (fun t => t^(-(5/2):ℝ)) := by
  have h := (beta_five_half_limit.isBigO_one ℝ).mul
    (isBigO_refl (fun t : ℝ => t^(-(5/2):ℝ)) atTop)
  refine h.congr' ((eventually_gt_atTop 0).mono fun t ht => ?_) (Eventually.of_forall fun _ => one_mul _)
  simp only [rpow_neg ht.le, mul_right_comm _ (beta t _), mul_inv_cancel₀
    (rpow_pos_of_pos ht _).ne', one_mul]

private theorem geometric_bound :
    (fun t : ℝ => (1/2:ℝ)^(t-1)) =O[atTop] (fun t => t^(-(5/2):ℝ)) := by
  have h := (isLittleO_exp_neg_mul_rpow_atTop
    (neg_pos.mpr (log_neg (by norm_num : (0:ℝ) < 1/2) (by norm_num))) (-(5/2))).isBigO
  exact (h.const_mul_left ((1/2:ℝ)⁻¹)).congr_left fun t => by
    rw [neg_neg, inv_mul_eq_div, rpow_sub_one (by norm_num), rpow_def_of_pos (by norm_num)]

/-- The two-term Mellin estimate for arbitrary real shifts tending to infinity. -/
theorem mellin_asymptotic :
    (fun t : ℝ => I delta t - deltaCoefficient * beta t (3/2))
      =O[atTop] (fun t => t^(-(5/2):ℝ)) := by
  obtain ⟨C, _, he⟩ := mellin_error_bound
  have hb := ((geometric_bound.const_mul_left (∫ q in (0:ℝ)..1, ‖rem q‖)).congr_left
    (fun _ => mul_comm _ _)).add (beta_five_half_bound.const_mul_left C)
  refine IsBigO.trans (IsBigO.of_bound 1 ?_) hb
  exact (eventually_ge_atTop 1).mono fun t ht => by
    simpa only [one_mul, norm_eq_abs, rem] using (he t ht).trans (le_abs_self _)

end Sun518.MS

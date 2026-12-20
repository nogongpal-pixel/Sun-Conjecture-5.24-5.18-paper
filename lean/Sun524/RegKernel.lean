import Sun524.RegLog
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries

/-! # Normal convergence after subtraction of the leading term

On `|t| < 1/16`, the derivative of the power of `m` costs a factor `log m`.
The bound `log m ≤ 4 m^(1/4)` still gives a summable majorant of order
`m^(-3/2)` for the differentiated series.
-/

noncomputable section
open Real Set

namespace Sun524

private def weight (m t : ℝ) : ℝ := m^(-1-4*t)
private def residual (m t : ℝ) : ℝ := exp (logCorr m t) - 1

private def interval := Ioo (-(1/16 : ℝ)) (1/16)

variable {m t : ℝ}

private theorem weight_deriv (hm : 1 ≤ m) (t : ℝ) :
    HasDerivAt (weight m) (weight m t * log m * (-4)) t := by
  have hd := ((hasDerivAt_id' t).const_mul 4).const_sub (-1)
  refine ((hasStrictDerivAt_const_rpow (by linarith : 0 < m) _).hasDerivAt.comp t
    hd).congr_deriv ?_
  unfold weight
  ring

private theorem weight_bound (hm : 1 ≤ m) (ht : t ∈ interval) :
    |weight m t| ≤ m^(-(1/2) : ℝ) := by
  have hp : 0 < m := by linarith
  unfold weight
  rw [abs_of_pos (rpow_pos_of_pos hp _)]
  exact rpow_le_rpow_of_exponent_le hm (by linarith [ht.1])

private theorem weight_deriv_bound (hm : 1 ≤ m) (ht : t ∈ interval) :
    |deriv (weight m) t| ≤ 16 * m^(-(1/2) : ℝ) := by
  have hp : 0 < m := by linarith
  have hl := log_le_rpow_div hp.le (by norm_num : (0:ℝ) < 1/4)
  rw [(weight_deriv hm t).deriv, abs_mul, abs_mul, abs_of_nonneg (log_nonneg hm),
    abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  unfold weight
  rw [abs_of_pos (rpow_pos_of_pos hp _)]
  calc
    _ ≤ m^(-(3/4) : ℝ) * (m^(1/4 : ℝ)/(1/4)) * 4 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (rpow_le_rpow_of_exponent_le hm (by linarith [ht.1])) hl
        (log_nonneg hm) (by positivity)) (by norm_num)
    _ = 16 * m^(-(1/2) : ℝ) := by
      rw [← mul_div_assoc, ← rpow_add hp, show -(3/4:ℝ)+1/4 = -(1/2) by norm_num]
      ring

private theorem exp_bound (hm : 1 ≤ m) (ht : t ∈ interval) :
    exp (logCorr m t) ≤ exp 17 := by
  apply exp_le_exp.mpr
  exact (le_abs_self _).trans ((logCorr_bound hm ht).trans
    (div_le_self (by norm_num) hm))

private theorem residual_bound (hm : 1 ≤ m) (ht : t ∈ interval) :
    |residual m t| ≤ exp 17 * (17/m) := by
  have hp : 0 < m := by linarith
  have h := logCorr_bound hm ht
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · calc
      _ ≤ exp (logCorr m t) * logCorr m t := by
        have h₁ := mul_le_mul_of_nonneg_left (add_one_le_exp (-logCorr m t))
          (exp_pos (logCorr m t)).le
        rw [← exp_add, add_neg_cancel, exp_zero] at h₁
        linarith
      _ ≤ exp 17 * (17/m) := by
        exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h)
          (exp_pos _).le).trans (mul_le_mul_of_nonneg_right (exp_bound hm ht) (by positivity))
  · have h₁ := (neg_le_abs _).trans h
    exact (show 1 - exp (logCorr m t) ≤ 17/m by linarith [add_one_le_exp (logCorr m t)]).trans
      (le_mul_of_one_le_left (by positivity) (one_le_exp_iff.mpr (by norm_num)))

private theorem residual_deriv (hm : 1 ≤ m) (ht : t ∈ interval) :
    HasDerivAt (residual m) (exp (logCorr m t) * deriv (logCorr m) t) t :=
  (logCorr_diff hm ⟨by linarith [ht.1], ht.2.le⟩).hasDerivAt.exp.sub_const 1

private theorem residual_deriv_bound (hm : 1 ≤ m) (ht : t ∈ interval) :
    |deriv (residual m) t| ≤ exp 17 * (17/m) := by
  rw [(residual_deriv hm ht).deriv, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_mul (exp_bound hm ht)
    (logCorr_deriv_bound hm ⟨by linarith [ht.1], ht.2.le⟩) (abs_nonneg _) (exp_pos _).le

private def majorant (m : ℝ) : ℝ := 17 * (m^(-(1/2) : ℝ) * (exp 17 * (17/m)))

private theorem majorant_summable : Summable (fun k : ℕ => majorant ((k:ℝ)+1)) := by
  have h : Summable (fun k : ℕ => 1/((k:ℝ)+1)^(3/2 : ℝ)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr
        (by norm_num : (1:ℝ) < 3/2)))
  apply (h.mul_left (17*exp 17*17)).congr
  intro k
  have hp : 0 < (k:ℝ)+1 := by positivity
  unfold majorant
  rw [rpow_neg hp.le, show (3/2:ℝ) = 1/2+1 by norm_num, rpow_add hp, rpow_one, one_div, mul_inv]
  ring

private theorem kernel_bound (hm : 1 ≤ m) (ht : t ∈ interval) :
    ‖regKernel m t‖ ≤ majorant m := by
  change ‖weight m t * residual m t‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul]
  have hp : 0 < m := by linarith
  exact (mul_le_mul (weight_bound hm ht) (residual_bound hm ht) (abs_nonneg _)
    (by positivity)).trans (le_mul_of_one_le_left (by positivity) (by norm_num))

private theorem kernel_deriv (hm : 1 ≤ m) (ht : t ∈ interval) :
    HasDerivAt (regKernel m) (deriv (weight m) t * residual m t +
      weight m t * deriv (residual m) t) t :=
  (weight_deriv hm t).differentiableAt.hasDerivAt.fun_mul
    (residual_deriv hm ht).differentiableAt.hasDerivAt

private theorem kernel_deriv_bound (hm : 1 ≤ m) (ht : t ∈ interval) :
    ‖deriv (regKernel m) t‖ ≤ majorant m := by
  have hp : 0 < m := by linarith
  rw [Real.norm_eq_abs, (kernel_deriv hm ht).deriv]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  refine (add_le_add
    (mul_le_mul (weight_deriv_bound hm ht) (residual_bound hm ht) (abs_nonneg _) (by positivity))
    (mul_le_mul (weight_bound hm ht) (residual_deriv_bound hm ht) (abs_nonneg _) (by positivity))).trans ?_
  unfold majorant
  exact le_of_eq (by ring)

theorem regKernel_summable {t : ℝ} (ht : t ∈ Ioo (-(1/16)) (1/16)) :
    Summable (fun k : ℕ => regKernel ((k:ℝ)+1) t) :=
  .of_norm_bounded majorant_summable fun k => kernel_bound (by simp) ht

theorem regKernel_sum_diff :
    DifferentiableAt ℝ (fun t => ∑' k : ℕ, regKernel ((k:ℝ)+1) t) 0 := by
  have h0 : (0 : ℝ) ∈ interval := by norm_num [interval]
  exact (hasDerivAt_tsum_of_isPreconnected
    (g := fun k : ℕ => regKernel ((k:ℝ)+1))
    (g' := fun k : ℕ => deriv (regKernel ((k:ℝ)+1)))
    majorant_summable isOpen_Ioo isPreconnected_Ioo
    (fun k t ht => (kernel_deriv (by simp) ht).differentiableAt.hasDerivAt)
    (fun k t ht => kernel_deriv_bound (by simp) ht)
    h0 (regKernel_summable h0) h0).differentiableAt

/-- The same summable majorant works if each index is increased by a
nonnegative real shift. -/
theorem regKernel_uniform :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ k : ℕ, ∀ m : ℝ, (k:ℝ)+1 ≤ m →
      ∀ t ∈ Ioo (-(1/16 : ℝ)) (1/16), ‖regKernel m t‖ ≤ u k := by
  refine ⟨_, majorant_summable, ?_⟩
  intro k m hm t ht
  have hp : 0 < (k:ℝ)+1 := by positivity
  have hm' : 0 < m := hp.trans_le hm
  apply (kernel_bound ((show 1 ≤ (k:ℝ)+1 by simp).trans hm) ht).trans
  unfold majorant
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    (rpow_le_rpow_of_nonpos hp hm (by norm_num))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) hp hm)
      (exp_pos _).le) (by positivity) (by positivity)) (by norm_num)

end Sun524

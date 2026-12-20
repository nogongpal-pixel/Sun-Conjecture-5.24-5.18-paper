import Manuscript.LogIntegral

/-! # The endpoint correction in Section 6

The full interval gives the exact main term. On the remaining compact
interval, Taylor's bound for the exponential is uniform.
-/

noncomputable section
open Real Filter Topology Asymptotics MeasureTheory Set
namespace Sun518.MS

private theorem correction_tail :
    (fun t => ∫ q in (1:ℝ)..1728, density t q * correction t q)
      =O[𝓝[>] (0:ℝ)] (fun t => t^3) := by
  let C := 2*log 1728
  have hC : 0 < C := mul_pos zero_lt_two (log_pos (by norm_num))
  apply IsBigO.of_bound (C^3 * |1728 - 1|)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (ge_mem_nhds (one_div_pos.mpr hC))] with t ht ht'
  change 0 < t at ht
  change t ≤ 1/C at ht'
  rw [norm_of_nonneg (pow_nonneg ht.le _), mul_right_comm, ← mul_pow]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro q hq
  rw [uIoc_of_le (by norm_num : (1:ℝ) ≤ 1728)] at hq
  have hq₀ : 0 < q := lt_trans zero_lt_one hq.1
  have hl : |L q| ≤ log 1728 := by
    rw [abs_of_nonpos (show L q ≤ 0 from log_nonpos (by positivity) (by linarith [hq.2])),
      L, log_div hq₀.ne' (by norm_num)]
    linarith [log_pos hq.1]
  have harg : |2*t*L q| ≤ C*t := by
    rw [abs_mul, abs_of_pos (show 0 < 2*t by positivity), show C*t = 2*t*log 1728 by unfold C; ring]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  have h := Real.exp_bound (harg.trans ((le_div_iff₀' hC).mp ht')) (by norm_num : 0 < 3)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [norm_eq_abs, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _)
    ((density_upper ht hq₀ hq.2).trans (div_le_self zero_le_one hq.1.le))).trans ?_
  rw [show correction t q = exp (2*t*L q) - (1 + 2*t*L q + (2*t*L q)^2/2) by unfold correction; ring]
  refine h.trans ((mul_le_of_le_one_right (by positivity) (by norm_num)).trans ?_)
  simpa using pow_le_pow_left₀ (abs_nonneg _) harg 3

theorem correction_full {t : ℝ} (ht : 0 < t) :
    IntervalIntegrable (fun q => density t q * correction t q) volume 0 1728 ∧
    (∫ q in (0:ℝ)..1728, density t q * correction t q) = -8/(3*t) := by
  have h₀ := log_moment ht 0
  have h₁ := log_moment ht 1
  have h₂ := log_moment ht 2
  have h₃ := log_moment (show 0 < 3*t by positivity) 0
  norm_num [Nat.factorial] at h₀ h₁ h₂ h₃
  have he : (fun q => density t q * correction t q) = fun q =>
      density (3*t) q - density t q - 2*t*(density t q * L q) -
        4*t^2*(density t q * (L q^2/2)) := by
    funext q
    simp only [density, correction, show 3*t*L q = t*L q + 2*t*L q by ring, exp_add]
    ring
  rw [he]
  have h₁' := h₁.1.const_mul (2*t)
  have h₂' := h₂.1.const_mul (4*t^2)
  refine ⟨(((h₃.1.sub h₀.1).sub h₁').sub h₂'), ?_⟩
  rw [intervalIntegral.integral_sub ((h₃.1.sub h₀.1).sub h₁') h₂',
    intervalIntegral.integral_sub (h₃.1.sub h₀.1) h₁', intervalIntegral.integral_sub h₃.1 h₀.1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h₀.2, h₁.2, h₂.2, h₃.2]
  field_simp
  ring

theorem correction_integrable {t : ℝ} (ht : 0 < t) :
    IntervalIntegrable (fun q => density t q * correction t q) volume 0 1 :=
  subinterval (correction_full ht).1 le_rfl zero_le_one (by norm_num)

theorem correction_expansion :
    (fun t => t^3 * (∫ q in (1:ℝ)..0, density t q * correction t q) - 8/3*t^2)
      =O[𝓝[>] (0:ℝ)] (fun t => t^6) := by
  refine ((isBigO_refl (fun t : ℝ => t^3) _).mul correction_tail).congr' ?_
    (Eventually.of_forall fun t => by ring)
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have h := intervalIntegral.integral_add_adjacent_intervals
    (correction_integrable ht).symm (correction_full ht).1
  rw [← h, (correction_full ht).2]
  field_simp
  ring

end Sun518.MS

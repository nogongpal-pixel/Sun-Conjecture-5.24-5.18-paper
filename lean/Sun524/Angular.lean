import Sun524.MomentDefs
import Sun524.Sine

/-! # Evaluation of the paired angular integral

Combining the two factors before integration keeps the cancellation at
both endpoints.
-/

namespace Sun524

open MeasureTheory Set Real

private theorem angular_identity (d t : ℝ) (ht : t ∈ Ioo 0 π)
    (hd : sin t * d = fMom t - hMom t) :
    d * (fMom t + hMom t) + t * (π - t) / sin t = π^2 / 4 := by
  have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hp : (sin (t/2) - cos (t/2))^2 = 1 - sin t := by
    have h := sin_two_mul (t/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
    linarith [sin_sq_add_cos_sq (t/2)]
  have hh : hMom t ^ 2 = (π/2)^2 * (1 - sin t) := by rw [hMom, mul_pow, hp]
  have he : d * (fMom t + hMom t) * sin t = fMom t ^ 2 - hMom t ^ 2 := by
    rw [mul_comm _ (sin t), ← mul_assoc, hd, sq_sub_sq]
    ring
  rw [hh, fMom] at he
  rw [fMom]
  field_simp
  linarith

/-- The regularized difference of the angular square integrals. -/
theorem angular_integral (D : ℝ → ℝ) (hc : Continuous D)
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, Real.sin t * D t = fMom t - hMom t) :
    (∫ t in (0 : ℝ)..Real.pi, D t * (fMom t + hMom t)) = Real.pi^3/4 - 7*zeta3 := by
  have hi : IntervalIntegrable (fun t => D t * (fMom t + hMom t)) volume 0 π :=
    Continuous.intervalIntegrable (hc.mul (by unfold fMom hMom; fun_prop)) _ _
  rw [eq_sub_iff_add_eq, ← sine_integral, ← intervalIntegral.integral_add hi sine_integrable]
  calc
    _ = ∫ _t in (0 : ℝ)..π, π^2 / 4 := by
      simp only [intervalIntegral.integral_of_le pi_pos.le, integral_Ioc_eq_integral_Ioo]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      exact angular_identity (D t) t ht (hD t (Ioo_subset_Icc_self ht))
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

end Sun524

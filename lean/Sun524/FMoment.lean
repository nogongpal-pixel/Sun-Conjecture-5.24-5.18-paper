import Sun524.MomentDefs
import Sun524.Poly
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Centered angular moments of the Legendre polynomials -/

noncomputable section
namespace Sun524
open Real intervalIntegral

private theorem angle_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (fun x => (2*(n:ℝ)+3) * sin x * leg (n+1) (cos x))
      (((n:ℝ)+2)^2 * leg (n+2) (cos t) - ((n:ℝ)+1)^2 * leg n (cos t)) t := by
  refine (((hasDerivAt_sin t).const_mul (2*(n:ℝ)+3)).fun_mul
    ((leg_differentiable (n+1) (cos t)).hasDerivAt.comp t (hasDerivAt_cos t))).congr_deriv ?_
  have hd := leg_deriv (n+1) (cos t)
  simp only [Nat.cast_succ, ← sin_sq, Function.comp_apply] at hd ⊢
  linear_combination -(2*(n:ℝ)+3) * hd - ((n:ℝ)+1) * leg_step n (cos t)

private theorem fMom_parts {v v' : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt v (v' t) t) (hc : Continuous v')
    (h0 : v 0 = 0) (hπ : v π = 0) :
    (∫ t in (0:ℝ)..π, fMom t * v' t) = -(∫ t in (0:ℝ)..π, v t) := by
  have hf (t : ℝ) : HasDerivAt fMom 1 t := (hasDerivAt_id' t).sub_const _
  simpa [h0, hπ] using integral_mul_deriv_eq_deriv_mul
    (u' := fun _ => (1:ℝ)) (v' := v') (a := 0) (b := π)
    (fun t _ => hf t) (fun t _ => hd t) intervalIntegral.intervalIntegrable_const
    (hc.intervalIntegrable _ _)

private def fm (n : ℕ) := ∫ t in (0:ℝ)..π, fMom t * leg n (cos t)

private theorem sin_leg_zero (n : ℕ) : (∫ t in (0:ℝ)..π, sin t * leg (n+1) (cos t)) = 0 := by
  have h := integral_comp_mul_deriv (f := cos) (f' := fun x => -sin x) (a := 0) (b := π)
    (fun x _ => hasDerivAt_cos x) continuous_sin.neg.continuousOn (leg_continuous (n+1))
  rw [cos_zero, cos_pi, integral_symm (-1) 1, leg_integral_zero _ (by omega)] at h
  simpa [Function.comp_def, mul_comm] using h

private theorem fm_step (n : ℕ) :
    ((n:ℝ)+2)^2 * fm (n+2) = ((n:ℝ)+1)^2 * fm n := by
  have hc (m : ℕ) : Continuous (fun t => leg m (cos t)) :=
    (leg_continuous m).comp continuous_cos
  have h := fMom_parts (angle_deriv n)
    ((continuous_const.mul (hc (n+2))).sub (continuous_const.mul (hc n))) (by simp) (by simp)
  simp_rw [mul_sub, mul_left_comm (fMom _), mul_assoc (2*(n:ℝ)+3)] at h
  have hf : Continuous fMom := continuous_id.sub continuous_const
  rw [integral_sub (continuous_const.mul (hf.mul (hc (n+2))) |>.intervalIntegrable _ _)
    (continuous_const.mul (hf.mul (hc n)) |>.intervalIntegrable _ _),
    integral_const_mul, integral_const_mul, integral_const_mul, sin_leg_zero, mul_zero,
    neg_zero, sub_eq_zero] at h
  exact h

private theorem fm_zero : fm 0 = 0 := by
  simp only [fm, leg, mul_one, fMom]
  rw [integral_sub (continuous_id'.intervalIntegrable _ _)
    intervalIntegral.intervalIntegrable_const, integral_id, integral_const, smul_eq_mul]
  ring

private theorem fm_one : fm 1 = -2 := by
  simpa [fm, leg, integral_sin, show (-1:ℝ)+ -1 = -2 by norm_num] using
    fMom_parts hasDerivAt_sin continuous_cos sin_zero sin_pi

/-- The centered moments vanish at even indices. At odd indices the
recurrence is solved by the square of a gamma quotient. -/
theorem f_moment (n : ℕ) :
    (∫ t in (0:ℝ)..π, fMom t * leg n (cos t)) =
      if Odd n then -(π/2)*(Gamma (((n:ℝ)+1)/2) / Gamma (((n:ℝ)+2)/2))^2 else 0 := by
  change fm n = _
  induction n using Nat.twoStepInduction with
  | zero => simp [fm_zero]
  | one =>
      norm_num [fm_one, Nat.odd_iff]
      rw [show (3:ℝ)/2 = 1/2+1 by norm_num, Gamma_add_one (by norm_num),
        Gamma_one_half_eq, mul_pow, sq_sqrt pi_pos.le]
      field_simp
  | more n ih _ =>
      apply mul_left_cancel₀ (by positivity : ((n:ℝ)+2)^2 ≠ 0)
      simp only [fm_step, ih, show Odd (n+2) ↔ Odd n by simp [Nat.odd_iff],
        Nat.cast_add, Nat.cast_ofNat]
      split
      · rw [show ((n:ℝ)+2+1)/2 = ((n:ℝ)+1)/2+1 by ring,
          show ((n:ℝ)+2+2)/2 = ((n:ℝ)+2)/2+1 by ring,
          Gamma_add_one (by positivity), Gamma_add_one (by positivity)]
        field_simp
      · simp

end Sun524

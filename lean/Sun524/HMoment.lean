import Sun524.Poly
import Sun524.MomentDefs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.LinearCombination

/-! # The half-angle Legendre moments

Two primitives give first-order recurrences for the integrals of each half-angle
factor against `Pₙ(cos t)`. This avoids passing to the limit in a generating
function near its singular endpoints.
-/

noncomputable section
open Real intervalIntegral
open MeasureTheory (volume)

namespace Sun524

private theorem moment_step {F u v : ℝ → ℝ} {a b : ℝ}
    (hu : Continuous u) (hv : Continuous v) (hF : F π = F 0)
    (hd : ∀ t, HasDerivAt F (a * u t - b * v t) t) :
    a * (∫ t in (0:ℝ)..π, u t) = b * (∫ t in (0:ℝ)..π, v t) := by
  have hu' : IntervalIntegrable (fun t => a * u t) volume 0 π :=
    (continuous_const.mul hu).intervalIntegrable _ _
  have hv' : IntervalIntegrable (fun t => b * v t) volume 0 π :=
    (continuous_const.mul hv).intervalIntegrable _ _
  have h := integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hu'.sub hv')
  rw [integral_sub hu' hv', integral_const_mul, integral_const_mul, hF, sub_self] at h
  exact sub_eq_zero.mp h

private theorem half_sin_deriv (t : ℝ) :
    HasDerivAt (fun x => sin (x/2)) (cos (t/2)/2) t :=
  (((hasDerivAt_id' t).div_const 2).sin).congr_deriv (by ring)

private theorem half_cos_deriv (t : ℝ) :
    HasDerivAt (fun x => cos (x/2)) (-sin (t/2)/2) t :=
  (((hasDerivAt_id' t).div_const 2).cos).congr_deriv (by ring)

private theorem leg_angle_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (fun x => leg n (cos x)) (deriv (leg n) (cos t) * -sin t) t :=
  (leg_differentiable n (cos t)).hasDerivAt.comp t (Real.hasDerivAt_cos t)

private theorem half_angle (t : ℝ) :
    sin (t/2) * sin t = cos (t/2) * (1 - cos t) ∧
    cos (t/2) * sin t = sin (t/2) * (1 + cos t) := by
  have hs : sin t = 2 * sin (t/2) * cos (t/2) := by
    simpa only [show 2*(t/2) = t by ring] using sin_two_mul (t/2)
  have hc : cos t = 2 * cos (t/2)^2 - 1 := by
    simpa only [show 2*(t/2) = t by ring] using cos_two_mul (t/2)
  rw [hs, hc]
  constructor
  · linear_combination 2 * cos (t/2) * sin_sq_add_cos_sq (t/2)
  · ring

private theorem cos_moment (n : ℕ) :
    ((n:ℝ)+1/2) * (∫ t in (0:ℝ)..π, cos (t/2) * leg n (cos t)) = 1 := by
  induction n with
  | zero =>
    have hd (t : ℝ) : HasDerivAt (fun x => 2*sin (x/2)) (cos (t/2)) t :=
      ((half_sin_deriv t).const_mul 2).congr_deriv (by ring)
    have hi : IntervalIntegrable (fun t : ℝ => cos (t/2)) volume 0 π :=
      (by fun_prop : Continuous (fun t : ℝ => cos (t/2))).intervalIntegrable _ _
    have h := integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi
    norm_num [leg, h]
  | succ n ih =>
    conv_rhs => rw [← ih]
    refine moment_step
      (F := fun t => sin (t/2) * (leg (n+1) (cos t) + leg n (cos t)))
      ((by fun_prop : Continuous (fun t : ℝ => cos (t/2))).mul
        ((leg_continuous _).comp continuous_cos))
      ((by fun_prop : Continuous (fun t : ℝ => cos (t/2))).mul
        ((leg_continuous _).comp continuous_cos)) ?_ ?_
    · simp [leg_neg_one, pow_succ]
    intro t
    refine ((half_sin_deriv t).fun_mul ((leg_angle_deriv (n+1) t).fun_add
      (leg_angle_deriv n t))).congr_deriv ?_
    rw [Nat.cast_succ]
    obtain ⟨hd, he⟩ := leg_deriv_pair n (cos t)
    linear_combination
      -(deriv (leg (n+1)) (cos t) + deriv (leg n) (cos t)) * (half_angle t).1
      - cos (t/2) * hd + cos (t/2) * he

private theorem sin_moment (n : ℕ) :
    ((n:ℝ)+1/2) * (∫ t in (0:ℝ)..π, sin (t/2) * leg n (cos t)) = (-1:ℝ)^n := by
  induction n with
  | zero =>
    have hd (t : ℝ) : HasDerivAt (fun x => -2*cos (x/2)) (sin (t/2)) t :=
      ((half_cos_deriv t).const_mul (-2)).congr_deriv (by ring)
    have hi : IntervalIntegrable (fun t : ℝ => sin (t/2)) volume 0 π :=
      (by fun_prop : Continuous (fun t : ℝ => sin (t/2))).intervalIntegrable _ _
    have h := integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi
    norm_num [leg, h]
  | succ n ih =>
    rw [pow_succ, mul_neg_one, ← ih, ← neg_mul]
    refine moment_step
      (F := fun t => -cos (t/2) * (leg (n+1) (cos t) - leg n (cos t)))
      ((by fun_prop : Continuous (fun t : ℝ => sin (t/2))).mul
        ((leg_continuous _).comp continuous_cos))
      ((by fun_prop : Continuous (fun t : ℝ => sin (t/2))).mul
        ((leg_continuous _).comp continuous_cos)) ?_ ?_
    · simp [leg_one]
    intro t
    refine ((half_cos_deriv t).neg.fun_mul ((leg_angle_deriv (n+1) t).fun_sub
      (leg_angle_deriv n t))).congr_deriv ?_
    rw [Nat.cast_succ, Pi.neg_apply]
    obtain ⟨hd, he⟩ := leg_deriv_pair n (cos t)
    linear_combination
      (deriv (leg (n+1)) (cos t) - deriv (leg n) (cos t)) * (half_angle t).2
      + sin (t/2) * hd + sin (t/2) * he

theorem h_moment (n : ℕ) :
    (∫ t in (0:ℝ)..π, hMom t * leg n (cos t)) =
      if Odd n then -π / ((n:ℝ)+1/2) else 0 := by
  have h₁ : IntervalIntegrable (fun t : ℝ => sin (t/2) * leg n (cos t)) volume 0 π :=
    ((by fun_prop : Continuous (fun t : ℝ => sin (t/2))).mul
      ((leg_continuous n).comp continuous_cos)).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun t : ℝ => cos (t/2) * leg n (cos t)) volume 0 π :=
    ((by fun_prop : Continuous (fun t : ℝ => cos (t/2))).mul
      ((leg_continuous n).comp continuous_cos)).intervalIntegrable _ _
  simp only [hMom, mul_assoc, sub_mul, integral_const_mul, integral_sub h₁ h₂]
  have hs := sin_moment n
  have hc := cos_moment n
  have hp : (n:ℝ) + 1/2 ≠ 0 := by positivity
  split_ifs with hn
  · rw [hn.neg_one_pow] at hs
    rw [eq_div_iff hp]
    linear_combination π/2 * hs - π/2 * hc
  · rw [(Nat.not_odd_iff_even.mp hn).neg_one_pow] at hs
    rw [mul_left_cancel₀ hp (hs.trans hc.symm), sub_self, mul_zero]

end Sun524

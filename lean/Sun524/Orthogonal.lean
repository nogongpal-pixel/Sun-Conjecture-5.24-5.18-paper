import Sun524.Poly
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Orthogonality and normalization of the Legendre polynomials

Apply the three-term recurrence to either factor of a product under the
integral. This moves a factor of `x` between the two polynomials and gives a
recurrence for their inner products.
-/

noncomputable section
namespace Sun524
open intervalIntegral Real

private def legInner (n m : ℕ) : ℝ := ∫ x in (-1:ℝ)..1, leg n x * leg m x

private theorem legInner_comm (n m : ℕ) : legInner n m = legInner m n := by
  exact integral_congr fun x _ => mul_comm _ _

private theorem leg_multiply (n : ℕ) (x : ℝ) :
    (2*(n:ℝ)+1)*x*leg n x = ((n:ℝ)+1)*leg (n+1) x + (n:ℝ)*leg (n-1) x := by
  by_cases hn : n = 0
  · simp [hn, leg]
  exact leg_recurrence n (by omega) x

private theorem transfer_left (n m : ℕ) :
    (2*(n:ℝ)+1) * (∫ x in (-1:ℝ)..1, x * leg n x * leg m x) =
      ((n:ℝ)+1)*legInner (n+1) m + (n:ℝ)*legInner (n-1) m := by
  unfold legInner
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((continuous_const.mul ((leg_continuous _).mul (leg_continuous _))).intervalIntegrable _ _)
      ((continuous_const.mul ((leg_continuous _).mul (leg_continuous _))).intervalIntegrable _ _)]
  refine integral_congr fun x _ => ?_
  linear_combination leg m x * leg_multiply n x

private theorem transfer (n m : ℕ) :
    (2*(n:ℝ)+1) * (((m:ℝ)+1)*legInner n (m+1) + (m:ℝ)*legInner n (m-1)) =
      (2*(m:ℝ)+1) * (((n:ℝ)+1)*legInner (n+1) m + (n:ℝ)*legInner (n-1) m) := by
  have he : (∫ x in (-1:ℝ)..1, x * leg m x * leg n x) =
      ∫ x in (-1:ℝ)..1, x * leg n x * leg m x :=
    integral_congr fun _ _ => mul_right_comm _ _ _
  rw [legInner_comm n (m+1), legInner_comm n (m-1), ← transfer_left, ← transfer_left, he]
  exact mul_left_comm _ _ _

private theorem legInner_zero (m n : ℕ) (hmn : m < n) : legInner n m = 0 := by
  induction m using Nat.strong_induction_on generalizing n with
  | h m ih =>
    cases m with
    | zero =>
      simp only [legInner, leg.eq_1, mul_one]
      exact leg_integral_zero n hmn
    | succ m =>
      have h := transfer n m
      rw [ih (m-1) (by omega) n (by omega), ih m (by omega) (n+1) (by omega),
        ih m (by omega) (n-1) (by omega)] at h
      simp only [mul_zero, add_zero] at h
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by positivity))).resolve_left
        (by positivity)

private theorem legInner_self (n : ℕ) : legInner n n = 1 / ((n:ℝ)+1/2) := by
  induction n with
  | zero =>
    simp only [legInner, leg.eq_1, one_mul, integral_const, smul_eq_mul]
    norm_num
  | succ n ih =>
    have h := transfer (n+1) n
    rw [legInner_zero (n-1) (n+1) (by omega), legInner_zero n (n+1+1) (by omega),
      Nat.add_sub_cancel, ih, Nat.cast_succ, mul_zero, add_zero, mul_zero, zero_add,
      mul_left_comm, mul_left_comm (2*(n:ℝ)+1)] at h
    have h' := mul_left_cancel₀ (by positivity : (n:ℝ)+1 ≠ 0) h
    rw [show (2*(n:ℝ)+1)*(1/((n:ℝ)+1/2)) = 2 by field_simp] at h'
    rw [Nat.cast_succ, eq_div_iff (by positivity)]
    change legInner (n+1) (n+1) * _ = _
    linarith only [h']

/-- Orthogonality on the original interval. -/
theorem leg_orthogonal_interval (n m : ℕ) :
    (∫ x in (-1:ℝ)..1, leg n x * leg m x) =
      if n = m then 1 / ((n:ℝ)+1/2) else 0 := by
  split
  · next h => subst m; exact legInner_self n
  · next h =>
      rcases lt_or_gt_of_ne h with h | h
      · exact (legInner_comm n m).trans (legInner_zero n m h)
      · exact legInner_zero m n h

/-- The angular version follows by the change of variables `x = cos t`. -/
theorem leg_orthogonal (n m : ℕ) :
    (∫ t in (0:ℝ)..Real.pi, Real.sin t * leg n (Real.cos t) * leg m (Real.cos t)) =
      if n = m then 1 / ((n:ℝ)+1/2) else 0 := by
  have h := integral_comp_mul_deriv (a := 0) (b := π) (f := cos) (f' := fun t => -sin t)
    (fun x _ => hasDerivAt_cos x) continuous_sin.neg.continuousOn
    ((leg_continuous n).mul (leg_continuous m))
  rw [cos_zero, cos_pi, integral_symm (-1:ℝ) 1, leg_orthogonal_interval] at h
  rw [← neg_inj, ← h, ← integral_neg]
  refine integral_congr fun t _ => ?_
  simp only [Function.comp_apply]
  ring1

end Sun524

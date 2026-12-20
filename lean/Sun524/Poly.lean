import Sun524.PolyDefs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.LinearCombination

/-! # Elementary properties of the Legendre polynomials in Section 6 -/

namespace Sun524
open intervalIntegral

private theorem leg_next (n : ℕ) :
    leg (n+2) = fun x =>
      ((2*(n:ℝ)+3)*x*leg (n+1) x - ((n:ℝ)+1)*leg n x)/((n:ℝ)+2) :=
  funext fun x => leg.eq_3 x n

theorem leg_step (n : ℕ) (x : ℝ) :
    (2*(n:ℝ)+3)*x*leg (n+1) x = ((n:ℝ)+2)*leg (n+2) x + ((n:ℝ)+1)*leg n x := by
  rw [leg_next, mul_div_cancel₀ _ (by positivity), sub_add_cancel]

theorem leg_recurrence (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    (2*(n:ℝ)+1)*x*leg n x = ((n:ℝ)+1)*leg (n+1) x + (n:ℝ)*leg (n-1) x := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.cast_succ, Nat.succ_sub_one]
    change (2*((n:ℝ)+1)+1)*x*leg (n+1) x =
      ((n:ℝ)+1+1)*leg (n+2) x + ((n:ℝ)+1)*leg n x
    linear_combination leg_step n x

theorem leg_one (n : ℕ) : leg n 1 = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => exact leg.eq_1 _
  | one => exact leg.eq_2 _
  | more n h h' =>
    simp only [leg_next, h, h']
    rw [div_eq_one_iff_eq (by positivity)]
    ring1

theorem leg_neg_one (n : ℕ) : leg n (-1) = (-1:ℝ)^n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [leg.eq_1, pow_zero]
  | one => rw [leg.eq_2, pow_one]
  | more n h h' =>
    simp only [leg_next, h, h']
    rw [pow_succ _ (n+1), pow_succ _ n, div_eq_iff (by positivity)]
    ring1

theorem leg_differentiable (n : ℕ) : Differentiable ℝ (leg n) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [show leg 0 = fun _ => 1 from funext leg.eq_1]
    exact differentiable_const 1
  | one =>
    rw [show leg 1 = fun x => x from funext leg.eq_2]
    exact differentiable_id
  | more n h h' =>
    rw [leg_next]
    fun_prop

theorem leg_continuous (n : ℕ) : Continuous (leg n) :=
  (leg_differentiable n).continuous

/-- Differentiate the three-term recurrence and propagate the two adjacent identities
together. This proof applies at the endpoints as well. -/
theorem leg_deriv_pair (n : ℕ) (x : ℝ) :
    deriv (leg (n+1)) x = ((n:ℝ)+1)*leg n x + x*deriv (leg n) x ∧
    x*deriv (leg (n+1)) x = ((n:ℝ)+1)*leg (n+1) x + deriv (leg n) x := by
  induction n with
  | zero =>
    rw [show leg 0 = fun _ => 1 from funext leg.eq_1,
      show leg (0+1) = fun x => x from funext leg.eq_2]
    simp
  | succ n ih =>
    have hd := (((((hasDerivAt_id' x).const_mul (2*(n:ℝ)+3)).fun_mul
      (leg_differentiable (n+1) x).hasDerivAt).fun_sub
      ((leg_differentiable n x).hasDerivAt.const_mul ((n:ℝ)+1))).div_const ((n:ℝ)+2)).deriv
    rw [← leg_next] at hd
    have h : deriv (leg (n+2)) x = ((n:ℝ)+2)*leg (n+1) x + x*deriv (leg (n+1)) x := by
      rw [hd, div_eq_iff (by positivity)]
      linear_combination ((n:ℝ)+1) * ih.2
    rw [Nat.cast_succ, show (n:ℝ)+1+1 = n+2 by ring]
    constructor
    · exact h
    · change x * deriv (leg (n+2)) x = ((n:ℝ)+2)*leg (n+2) x + deriv (leg (n+1)) x
      rw [h]
      linear_combination leg_step n x + x * ih.2 - ih.1

theorem leg_deriv (n : ℕ) (x : ℝ) :
    (1-x^2) * deriv (leg n) x = ((n:ℝ)+1) * (x*leg n x - leg (n+1) x) := by
  obtain ⟨h₁, h₂⟩ := leg_deriv_pair n x
  linear_combination x*h₁ - h₂

/-- The antiderivative `P_{n+1}(x) - x P_n(x)` of `n P_n(x)` vanishes at both ends. -/
theorem leg_integral_zero (n : ℕ) (hn : 1 ≤ n) : (∫ x in (-1:ℝ)..1, leg n x) = 0 := by
  have hd (x : ℝ) :
      HasDerivAt (fun y => leg (n+1) y - y * leg n y) ((n:ℝ) * leg n x) x := by
    convert (leg_differentiable (n+1) x).hasDerivAt.fun_sub
      ((hasDerivAt_id' x).fun_mul (leg_differentiable n x).hasDerivAt) using 1
    rw [(leg_deriv_pair n x).1]
    ring1
  have h := integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((continuous_const.mul (leg_continuous n)).intervalIntegrable (-1) 1)
  rw [integral_const_mul, leg_one, leg_one, leg_neg_one, leg_neg_one, pow_succ] at h
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  exact (mul_eq_zero.mp (show (n:ℝ) * (∫ x in (-1:ℝ)..1, leg n x) = 0 by
    rw [h]; ring)).resolve_left hn'

/-- The recurrence contracts the square of the difference between neighboring
polynomials after subtracting the linear term. -/
private theorem leg_energy (n : ℕ) (x : ℝ) :
    (leg (n+1) x - x*leg n x)^2 + (1-x^2)*(leg n x)^2 ≤ 1-x^2 := by
  induction n with
  | zero => simp [leg]
  | succ n ih =>
    have hstep : leg (n+2) x - x*leg (n+1) x =
        (((n:ℝ)+1)/((n:ℝ)+2)) * (x*leg (n+1) x - leg n x) := by
      rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
      linear_combination -leg_step n x
    have hr : (((n:ℝ)+1)/((n:ℝ)+2))^2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_of_pos (by positivity), div_le_one (by positivity)]
      linarith
    have hs := mul_le_of_le_one_left (sq_nonneg (x*leg (n+1) x - leg n x)) hr
    change (leg (n+2) x - x*leg (n+1) x)^2 + (1-x^2)*(leg (n+1) x)^2 ≤ _
    rw [hstep, mul_pow]
    linarith only [hs, ih]

theorem leg_bound (n : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (-1) 1) : |leg n x| ≤ 1 := by
  rcases hx.1.eq_or_lt with h | hl
  · rw [← h, leg_neg_one, abs_pow]
    simp
  rcases hx.2.eq_or_lt with h | hu
  · rw [h, leg_one, abs_one]
  have hp : 0 < 1-x^2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one x).mpr (abs_lt.mpr ⟨hl, hu⟩))
  apply (sq_le_one_iff_abs_le_one _).mp
  apply le_of_mul_le_mul_left _ hp
  rw [mul_one]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans (leg_energy n x)

end Sun524

import Sun524.WZDefs

/-! # Vanishing boundary terms in the initial WZ row

Both gamma quotients contract by a factor at most one half at positive
arguments. A quadratic weight accommodates the two rational boundary factors
and the polynomial in the alternating comparison series.
-/

namespace Sun524

open Filter
open scoped Topology

private theorem r_bound {x : ℝ} (hx : 0 < x) : |r x| ≤ 1 / 2 := by
  unfold r
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  calc
    _ ≤ 9 / 2 * (x + 1/2)^8 := by gcongr; norm_num
    _ = 1/2 * ((x + 1/2)^5 * (x + 1/2) * (3 * (x + 1/2)) * (3 * (x + 1/2))) := by ring
    _ ≤ _ := by gcongr <;> linarith

private theorem q_bound {x : ℝ} (hx : 0 < x) :
    |(x + 1/2)^5 / (4 * (x + 1)^5)| ≤ 1 / 2 := by
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  calc
    _ ≤ (x + 1)^5 := by gcongr; norm_num
    _ ≤ _ := by linarith [show 0 ≤ (x + 1)^5 by positivity]

private theorem eventually_four (t : ℝ) (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, 4 ≤ (n : ℝ) + t := by
  filter_upwards [eventually_ge_atTop 4] with n hn
  exact le_trans (by exact_mod_cast hn : (4 : ℝ) ≤ n) (le_add_of_nonneg_right ht.le)

/-- Once `x ≥ 4`, advancing by one multiplies the weight by at most `25 / 16`. -/
private theorem quadratic_summable (f : ℝ → ℝ) (t : ℝ) (ht : 0 < t)
    (hf : ∀ x : ℝ, 0 < x → |f (x + 1)| ≤ 1/2 * |f x|) :
    Summable (fun n : ℕ => ((n : ℝ) + t)^2 * |f (n + t)|) := by
  refine summable_of_ratio_norm_eventually_le (r := 25/32) (by norm_num) ?_
  filter_upwards [eventually_four t ht] with n hn
  rw [Nat.cast_add, Nat.cast_one, add_right_comm (n : ℝ) 1 t]
  have e (x : ℝ) : ‖x^2 * |f x|‖ = x^2 * |f x| := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [e, e]
  calc
    _ ≤ (5/4 * ((n : ℝ) + t))^2 * (1/2 * |f (n + t)|) := by
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2)
        (hf _ (by positivity)) (abs_nonneg _) (sq_nonneg _)
    _ = _ := by ring

private theorem M_bound {x : ℝ} (hx : 4 ≤ x) : |M x| ≤ 6 * x^2 := by
  have h : 0 < x := by linarith
  have hd : 0 < 2*x - 1 := by linarith
  unfold M
  rw [abs_div, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos h, abs_of_pos hd,
    abs_of_pos (show 0 < 6*x - 1 by linarith), abs_of_nonpos (show 3/2 - x ≤ 0 by linarith),
    div_le_iff₀ (by positivity)]
  calc
    _ ≤ x^4 * (6*x) * x := by gcongr <;> linarith
    _ = 6 * x^2 * x^4 := by ring
    _ ≤ _ := by gcongr; linarith

private theorem N_bound {x : ℝ} (hx : 4 ≤ x) : |N x| ≤ 2 * x^2 := by
  have h : 0 < x := by linarith
  have hd : 0 < 2*x - 1 := by linarith
  unfold N
  rw [abs_div, abs_mul, abs_pow, abs_pow, abs_of_pos h, abs_of_pos hd,
    abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by positivity)]
  calc
    _ = 2 * x^2 * x^2 := by ring
    _ ≤ _ := by gcongr; linarith

private theorem p_bound {x : ℝ} (hx : 4 ≤ x) : |p x| ≤ 29 * x^2 := by
  have h : 0 < x := by linarith
  unfold p
  rw [abs_of_pos (by positivity)]
  nlinarith

/-- The two boundary sequences tend to zero and the comparison series converges
absolutely for every positive real shift. -/
theorem tails
    (hr : ∀ x : ℝ, -(1/6 : ℝ) < x → B (x+1) = r x * B x)
    (hq : ∀ x : ℝ, 0 < x → A (x+1) = (x+1/2)^5 / (4*(x+1)^5) * A x)
    (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n : ℕ => B (n+t) * M (n+t)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => C (n+t) * N (n+t)) atTop (𝓝 0) ∧
    Summable (fun n : ℕ => (-1 : ℝ)^n * p (n+t) * A (n+t)) := by
  have hB := quadratic_summable B t ht fun x hx => by
    rw [hr x (by linarith), abs_mul]
    exact mul_le_mul_of_nonneg_right (r_bound hx) (abs_nonneg _)
  have hA := quadratic_summable A t ht fun x hx => by
    rw [hq x hx, abs_mul]
    exact mul_le_mul_of_nonneg_right (q_bound hx) (abs_nonneg _)
  refine ⟨Summable.tendsto_atTop_zero ?_, Summable.tendsto_atTop_zero ?_, ?_⟩
  · apply (hB.mul_left 6).of_norm_bounded_eventually_nat
    filter_upwards [eventually_four t ht] with n hn
    rw [Real.norm_eq_abs, abs_mul, mul_comm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (M_bound hn) (abs_nonneg _)
  · apply (hA.mul_left 2).of_norm_bounded_eventually_nat
    filter_upwards [eventually_four t ht] with n hn
    rw [C, Real.norm_eq_abs, abs_mul, abs_mul, mul_comm _ |N _|, ← mul_assoc 2]
    exact mul_le_mul (N_bound hn)
      (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))
      (by positivity) (by positivity)
  · apply (hA.mul_left 29).of_norm_bounded_eventually_nat
    filter_upwards [eventually_four t ht] with n hn
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      ← mul_assoc 29]
    exact mul_le_mul_of_nonneg_right (p_bound hn) (abs_nonneg _)

end Sun524

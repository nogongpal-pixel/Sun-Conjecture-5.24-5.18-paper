import Sun524.SecondPair
import Sun524.Gamma
import Sun524.Tails
import Sun524.Upper

/-! # Guillera's transformation for positive real shifts

The summands on the left of the second WZ identity are nonnegative. Summing
that identity gives both the recurrence for `Y` and the bound `Y t ≤ p t`.
The latter controls the remainder in the iterated recurrence by the terms
of the absolutely convergent comparison series.
-/

namespace Sun524

open Filter
open scoped Topology

private theorem V_nonneg (t : ℝ) (ht : 0 < t) (k : ℕ) : 0 ≤ V t k := by
  unfold V b
  positivity

private theorem q_nonneg (t : ℝ) (ht : 0 < t) : 0 ≤ q t := by
  unfold q
  positivity

private theorem V_pair_sum (t : ℝ) (ht : 0 < t) :
    HasSum (fun k => V t k + q t * V (t+1) k) (p t) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun k => add_nonneg (V_nonneg t ht k)
    (mul_nonneg (q_nonneg t ht) (V_nonneg (t+1) (by positivity) k))) _).2
  have h0 : Z t 0 = p t := by simp [Z, b, poch]
  simp_rw [WZ2 t ht, Finset.sum_range_sub']
  simpa only [sub_zero, h0] using (Z_tendsto t ht).const_sub (Z t 0)

/-- Convergence of the nonnegative half of the bilateral series. -/
theorem V_summable (t : ℝ) (ht : 0 < t) : Summable (V t) := by
  refine .of_nonneg_of_le (V_nonneg t ht) (fun k => le_add_of_nonneg_right ?_)
    (V_pair_sum t ht).summable
  exact mul_nonneg (q_nonneg t ht) (V_nonneg (t+1) (by positivity) k)

/-- Summing the second WZ identity over all nonnegative indices. -/
theorem Y_recurrence (t : ℝ) (ht : 0 < t) : Y t + q t * Y (t+1) = p t :=
  ((V_summable t ht).hasSum.add
    ((V_summable (t+1) (by positivity)).hasSum.mul_left (q t))).unique (V_pair_sum t ht)

private theorem Y_bounds (t : ℝ) (ht : 0 < t) : 0 ≤ Y t ∧ Y t ≤ p t := by
  refine ⟨tsum_nonneg (V_nonneg t ht), ?_⟩
  rw [← Y_recurrence t ht]
  exact le_add_of_nonneg_right (mul_nonneg (q_nonneg t ht)
    (tsum_nonneg (V_nonneg (t+1) (by positivity))))

/-- Guillera's transformation, obtained by iterating the recurrence for `Y`. -/
theorem guillera (t : ℝ) (ht : 0 < t) : A t * Y t = U t := by
  let f (n : ℕ) := (-1 : ℝ)^n * Y (n+t) * A (n+t)
  have hu := (tails B_shift (fun x hx => A_shift x hx.le) t ht).2.2
  have hf : Summable f := by
    apply hu.abs.of_norm_bounded
    intro n
    have hy := Y_bounds (n+t) (by positivity)
    simp only [f, Real.norm_eq_abs, abs_mul, abs_of_nonneg hy.1]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hy.2.trans (le_abs_self _)) (abs_nonneg _)) (abs_nonneg _)
  have hdiff (n : ℕ) :
      (-1 : ℝ)^n * p (n+t) * A (n+t) = f n - f (n+1) := by
    have hn : 0 < (n : ℝ) + t := by positivity
    have hq : A (n+t+1) = q (n+t) * A (n+t) := A_shift _ hn.le
    unfold f
    rw [pow_succ, Nat.cast_succ, add_right_comm (n : ℝ) 1 t, hq, ← Y_recurrence _ hn]
    ring
  have h : Tendsto (fun m => ∑ n ∈ Finset.range m, (-1 : ℝ)^n * p (n+t) * A (n+t))
      atTop (𝓝 (U t)) := hu.hasSum.tendsto_sum_nat
  simp_rw [hdiff, Finset.sum_range_sub'] at h
  have h0 : f 0 = A t * Y t := by simp [f, mul_comm]
  simpa only [sub_zero, h0] using
    tendsto_nhds_unique (hf.tendsto_atTop_zero.const_sub (f 0)) h

end Sun524

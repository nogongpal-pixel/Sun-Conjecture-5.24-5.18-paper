import Sun518.Beta
import Sun518.MomentDefs

/-! # Absolute convergence of the moments at the common point -/

namespace Sun518

theorem w_u_nonneg (t : ℝ) (ht : 0 ≤ t) (n : ℕ) : 0 ≤ w t u n :=
  mul_nonneg (b_pos t ht n).le (Real.rpow_nonneg (by unfold u; positivity) _)

theorem summable_mom (t : ℝ) (ht : 0 ≤ t) (j : ℕ) :
    Summable (fun n : ℕ => w t u n * ((n:ℝ)+t)^j) := by
  have hs := (summable_pow_mul_geometric_of_norm_lt_one j
    (r := u) (by norm_num [u])).mul_left ((1+t)^j / u)
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (w_u_nonneg t ht n) (by positivity))
    (fun n => ?_) ((summable_nat_add_iff 1).2 hs)
  have hu : 0 < u := by norm_num [u]
  have hw : w t u n ≤ u^n := by
    rw [w, Real.rpow_add hu, Real.rpow_natCast]
    exact (mul_le_of_le_one_left (by positivity) (b_le_one t ht n)).trans
      (mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one hu.le (by norm_num [u]) ht))
  have hx : (n:ℝ)+t ≤ ((n:ℝ)+1)*(1+t) := by nlinarith [mul_nonneg (Nat.cast_nonneg n) ht]
  refine (mul_le_mul hw (pow_le_pow_left₀ (by positivity) hx j)
    (by positivity) (by positivity)).trans_eq ?_
  rw [Nat.cast_succ, pow_succ, mul_pow]
  field_simp

end Sun518

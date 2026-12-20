import Sun524.JDefs

/-! # Uniform ratio bounds for the correction series

Pair each of the two linear ratios with a copy of the quadratic ratio.
The factor `k + 1/2` cancels from their bounds. For positive indices the
remaining square is bounded above by a cube that telescopes in products.
-/

namespace Sun524

private theorem first_ratio (k : ℕ) (z : ℂ) (hz : ‖z‖ < 1 / 1000)
    (w : ℂ) (hw : 1 / 2 ≤ w.re) :
    ‖(2 * (k : ℂ) + w - z) / (2 * (k : ℂ) + w + 3 * z)‖ ≤
      ((k : ℝ) + 1 / 2) / (k + 49 / 100) := by
  have hb : (k : ℝ) + 49 / 100 ≤ ‖2 * (k : ℂ) + w + 3 * z‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    norm_num [Complex.mul_re]
    linarith [(abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt hz)).1, Nat.cast_nonneg (α := ℝ) k]
  have ha : ‖2 * (k : ℂ) + w - z‖ ≤ ‖2 * (k : ℂ) + w + 3 * z‖ + 1 / 100 := by
    rw [show 2 * (k : ℂ) + w - z = 2 * (k : ℂ) + w + 3 * z - 4 * z by ring]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul, Complex.norm_ofNat]
    linarith
  rw [norm_div, div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hb) (by positivity)]
  refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans ?_
  linarith

private theorem second_ratio (k : ℕ) (z : ℂ) (hz : ‖z‖ < 1 / 1000) :
    ‖(((k : ℂ) + z + 1 / 2) * ((k : ℂ) + z - 1 / 2)) /
      (((k : ℂ) + 1 / 2) * ((k : ℂ) + 1 + 1 / 2))‖ ≤
      (((k : ℝ) + 51 / 100) * (|(k : ℝ) - 1 / 2| + 1 / 100)) /
        ((k + 1 / 2) * (k + 3 / 2)) := by
  have hp : ‖(k : ℂ) + z + 1 / 2‖ ≤ (k : ℝ) + 51 / 100 := by
    refine (norm_add_le_of_le (norm_add_le _ _) le_rfl).trans ?_
    norm_num [norm_div]
    linarith
  have hm : ‖(k : ℂ) + z - 1 / 2‖ ≤ |(k : ℝ) - 1 / 2| + 1 / 100 := by
    rw [add_sub_right_comm]
    refine norm_add_le_of_le ?_ (by linarith : ‖z‖ ≤ 1 / 100)
    exact le_of_eq (by simpa using Complex.norm_real ((k : ℝ) - 1 / 2))
  rw [norm_div]
  refine div_le_div₀ (by positivity) (norm_mul_le_of_le hp hm) (by positivity) ?_
  rw [norm_mul]
  gcongr <;> refine le_trans ?_ (Complex.re_le_norm _) <;> norm_num
  linarith

private theorem uc_estimate (k : ℕ) (z : ℂ) (hz : ‖z‖ < 1 / 1000) :
    ‖uc z k‖ ≤ ((((k : ℝ) + 51 / 100) * (|(k : ℝ) - 1 / 2| + 1 / 100)) /
        ((k + 49 / 100) * (k + 3 / 2))) ^ 2 := by
  rw [uc, mul_div_mul_comm, sq, mul_mul_mul_comm]
  have h := second_ratio k z hz
  refine (norm_mul_le_of_le
      (norm_mul_le_of_le (first_ratio k z hz (1 / 2) (by norm_num)) h)
      (norm_mul_le_of_le (first_ratio k z hz (3 / 2) (by norm_num)) h)).trans_eq ?_
  rw [← sq]
  congr 1
  field_simp

private theorem cube_comparison (t : ℝ) (ht : 1 ≤ t) :
    ((t - 1 / 4) / (t + 3 / 2)) ^ 2 ≤ (t / (t + 1)) ^ 3 := by
  rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have nonneg : 0 ≤ t := by linarith
  linarith [pow_nonneg nonneg 4, pow_nonneg nonneg 3, sq_nonneg t]

/-- For positive indices the successive-term ratios are dominated by a telescoping cube. -/
theorem uc_bound (k : ℕ) (hk : 1 ≤ k) (z : ℂ) (hz : ‖z‖ < 1 / 1000) :
    ‖uc z k‖ ≤ ((k : ℝ) / (k + 1)) ^ 3 := by
  have ht : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine (uc_estimate k z hz).trans (le_trans ?_ (cube_comparison k ht))
  apply pow_le_pow_left₀ (by positivity)
  rw [abs_of_nonneg (show 0 ≤ (k : ℝ) - 1 / 2 by linarith),
    ← div_div, div_le_div_iff_of_pos_right (by positivity), div_le_iff₀ (by positivity)]
  linarith

/-- A uniform bound for the initial ratio. -/
theorem uc_zero_bound (z : ℂ) (hz : ‖z‖ < 1 / 1000) : ‖uc z 0‖ ≤ 100 := by
  exact (uc_estimate 0 z hz).trans (by norm_num)

end Sun524

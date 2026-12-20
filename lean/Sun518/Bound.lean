import Sun518.Gamma

/-! # Uniform convergence on the shifted disk

The five linear factors of the shift quotient have modulus at most one
after division by `z+1`. Thus the gamma quotient decreases geometrically
with ratio bounded by `rho`, starting from the unshifted disk.
-/

namespace Sun518

/-- Comparison of the shifted factors through their real parts. -/
theorem ratio_bound (z : ℂ) (hz : -(1 / 6 : ℝ) < z.re) :
    ‖rc z‖ ≤ rho := by
  have h (w : ℂ) (hw : w.im = 0) (hlo : 1/6 ≤ w.re) (hhi : w.re ≤ 1) :
      ‖z + w‖ ≤ ‖z + 1‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp [Complex.sq_norm, Complex.normSq_apply, hw]
    exact mul_self_le_mul_self (by linarith) (by linarith)
  simp only [rho, rc, norm_div, norm_mul, norm_pow, Complex.norm_ofNat]
  apply div_le_of_le_mul₀ (by positivity) (by positivity)
  rw [show ‖z + 1‖ ^ 5 = ‖z + 1‖ * ‖z + 1‖ * ‖z + 1‖ * ‖z + 1‖ * ‖z + 1‖ by ring]
  gcongr <;> apply h <;> norm_num

private theorem geometric_bound :
    ∃ C : ℝ, ∀ (n : ℕ) (z : ℂ), ‖z‖ < 1 / 12 →
      ‖Bc ((n : ℂ) + z)‖ ≤ C * rho ^ (n + 1) := by
  have hc : ContinuousOn Bc (Metric.closedBall (0 : ℂ) (1 / 12)) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact (Bc_cont x (by linarith [(abs_le.mp (Complex.abs_re_le_norm x)).1])).continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
  refine ⟨M / rho, fun n z hz => ?_⟩
  induction n with
  | zero =>
    simpa [div_mul_cancel₀ _ (show rho ≠ 0 by norm_num [rho])] using hM z
      (by simpa [Metric.mem_closedBall] using hz.le)
  | succ n ih =>
    have hdom : -(1 / 6 : ℝ) < ((n:ℂ) + z).re := by
      simp only [Complex.add_re, Complex.natCast_re]
      linarith [(abs_le.mp (Complex.abs_re_le_norm z)).1, Nat.cast_nonneg (α := ℝ) n]
    rw [Nat.cast_succ, add_right_comm, Bc_shift _ hdom]
    exact (norm_mul_le_of_le (ratio_bound _ hdom) ih).trans_eq (by ring)

private theorem polynomial_bound (x : ℂ) (u : ℝ) (hu : 1 ≤ u) (hx : ‖x‖ ≤ u) :
    ‖Pc x‖ ≤ 667 * u ^ 2 := by
  have hp (m : ℕ) (hm : m ≤ 2) : ‖x ^ m‖ ≤ u ^ 2 :=
    (norm_pow_le _ _).trans ((pow_le_pow_left₀ (norm_nonneg _) hx _).trans
      (pow_le_pow_right₀ hu hm))
  have hx₁ : ‖x‖ ≤ u ^ 2 := by simpa using hp 1 (by decide)
  have hx₀ : ‖(9 : ℂ)‖ ≤ 9 * u ^ 2 := by
    simpa using mul_le_mul_of_nonneg_left (hp 0 (by decide)) (by norm_num : (0:ℝ) ≤ 9)
  refine (norm_add_le_of_le (norm_add_le_of_le
    (norm_mul_le_of_le le_rfl (hp 2 le_rfl))
    (norm_mul_le_of_le le_rfl hx₁)) hx₀).trans_eq ?_
  norm_num
  ring

private theorem translated_polynomial_bound (n : ℕ) (z : ℂ) (hz : ‖z‖ < 1 / 12) :
    ‖Pc ((n : ℂ) + z)‖ ≤ 667 * ((n : ℝ) + 1) ^ 2 := by
  have hx : ‖(n : ℂ) + z‖ ≤ (n : ℝ) + 1 := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_natCast]
    linarith
  exact polynomial_bound _ _ (le_add_of_nonneg_left (Nat.cast_nonneg n)) hx

/-- A summable majorant on the disk of radius `1/12` about zero. -/
theorem majorant :
    ∃ b : ℕ → ℝ, Summable b ∧
      ∀ (n : ℕ) (z : ℂ), ‖z‖ < 1 / 12 → ‖gc ((n : ℂ) + z)‖ ≤ b n := by
  obtain ⟨C, hC⟩ := geometric_bound
  have hs := (summable_pow_mul_geometric_of_norm_lt_one 2
    (r := rho) (by norm_num [rho])).mul_left (667 * C)
  refine ⟨_, (summable_nat_add_iff 1).2 hs, ?_⟩
  intro n z hz
  refine (norm_mul_le_of_le (translated_polynomial_bound n z hz) (hC n z hz)).trans_eq ?_
  push_cast
  ring

end Sun518

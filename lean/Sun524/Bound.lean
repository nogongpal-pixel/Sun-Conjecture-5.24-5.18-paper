import Sun524.Defs

/-! # Uniform convergence of the translated gamma quotient

The recurrence contracts by a factor of at most `1/2` from the second
translate onward. A single compact disk controls the first two translates.
-/

namespace Sun524

private theorem ratio_bound (n : ℕ) (hn : 1 ≤ n) (z : ℂ) (hz : ‖z‖ < 1 / 12) :
    ‖rc ((n : ℂ) + z)‖ ≤ 1 / 2 := by
  have hr := (abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt hz)).1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h : ‖(n : ℂ) + z + 1 / 2‖ ≤ (n : ℝ) + 7 / 12 := by
    refine (norm_add_le_of_le (norm_add_le _ _) le_rfl).trans ?_
    norm_num [norm_div]
    linarith
  have h₁ : ‖(n : ℂ) + z + 1 / 2‖ ≤ ‖(n : ℂ) + z + 1‖ := by
    refine h.trans (le_trans ?_ (Complex.re_le_norm _))
    norm_num
    linarith
  have h₃ (w : ℂ) (hw : 1 / 2 ≤ w.re) :
      2 * ‖(n : ℂ) + z + 1 / 2‖ ≤ ‖3 * ((n : ℂ) + z) + w‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    norm_num [Complex.mul_re]
    linarith
  simp only [rc, norm_div, norm_mul, norm_pow, Complex.norm_ofNat]
  apply div_le_of_le_mul₀ (by positivity) (by norm_num)
  -- Pair five numerator factors with the first denominator factor and the other three
  -- with the three shifted linear factors.
  let a := ‖(n : ℂ) + z + 1 / 2‖
  calc
    4 * a ^ 8 = 1 / 2 * (a ^ 5 * (2 * a) * (2 * a) * (2 * a)) := by ring
    _ ≤ _ := by gcongr <;> apply h₃ <;> norm_num

-- The disk of radius 7/12 centered at 1/2 contains both initial disks and lies in the
-- open half-plane where continuity is assumed.
private theorem initial_bound (hd : ∀ z : ℂ, -(1 / 6 : ℝ) < z.re → ContinuousAt Bc z) :
    ∃ M : ℝ, ∀ n : ℕ, n ≤ 1 → ∀ z : ℂ, ‖z‖ < 1 / 12 → ‖Bc ((n : ℂ) + z)‖ ≤ M := by
  have hc : ContinuousOn Bc (Metric.closedBall (1 / 2 : ℂ) (7 / 12)) := by
    intro x hx
    refine (hd x ?_).continuousWithinAt
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans hx)).1
    norm_num at h
    linarith
  obtain ⟨M, hM⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
  refine ⟨M, fun n hn z hz => hM _ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_right_comm]
  have hm : ‖(n : ℂ) - 1 / 2‖ ≤ 1 / 2 := by
    interval_cases n <;> norm_num [show (1 : ℂ) - 1 / 2 = 1 / 2 by ring, norm_div]
  exact (norm_add_le _ _).trans (by linarith)

private theorem geometric_bound
    (hr : ∀ z : ℂ, -(1 / 6 : ℝ) < z.re → Bc (z + 1) = rc z * Bc z)
    (hd : ∀ z : ℂ, -(1 / 6 : ℝ) < z.re → ContinuousAt Bc z) :
    ∃ C : ℝ, ∀ (n : ℕ) (z : ℂ), ‖z‖ < 1 / 12 →
      ‖Bc ((n : ℂ) + z)‖ ≤ C * (1 / 2) ^ (n + 1) := by
  obtain ⟨M, hM⟩ := initial_bound hd
  refine ⟨4 * M, fun n z hz => ?_⟩
  rcases n with _ | n
  · have h := hM 0 (by decide) z hz
    norm_num at h ⊢
    linarith [norm_nonneg (Bc z)]
  induction n
  · have h := hM 1 le_rfl z hz
    norm_num at h ⊢
    linarith
  rename_i n ih
  have hdom : -(1 / 6 : ℝ) < ((↑(n + 1) : ℂ) + z).re := by
    norm_num
    linarith [(abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt hz)).1, Nat.cast_nonneg (α := ℝ) n]
  rw [Nat.cast_succ, add_right_comm, hr _ hdom]
  refine (norm_mul_le_of_le (ratio_bound (n + 1) (Nat.succ_pos n) z hz) ih).trans_eq ?_
  ring

private theorem polynomial_bound (x : ℂ) (u : ℝ) (hu : 1 ≤ u) (hx : ‖x‖ ≤ u) :
    ‖Pc x‖ ≤ 159 * u ^ 3 := by
  have hp (m : ℕ) (hm : m ≤ 3) : ‖x ^ m‖ ≤ u ^ 3 :=
    (norm_pow_le _ _).trans ((pow_le_pow_left₀ (norm_nonneg _) hx _).trans
      (pow_le_pow_right₀ hu hm))
  have hx₁ : ‖x‖ ≤ u ^ 3 := by simpa using hp 1 (by decide)
  have hx₀ : ‖(1 : ℂ)‖ ≤ u ^ 3 := by simpa using hp 0 (by decide)
  refine (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
    (norm_mul_le_of_le le_rfl (hp 3 le_rfl))
    (norm_mul_le_of_le le_rfl (hp 2 (by decide))))
    (norm_mul_le_of_le le_rfl hx₁)) hx₀).trans_eq ?_
  norm_num
  ring

private theorem quotient_bound (n : ℕ) (z : ℂ) (hz : ‖z‖ < 1 / 12) :
    ‖Pc ((n : ℂ) + z) / (6 * ((n : ℂ) + z) + 1)‖ ≤ 318 * ((n : ℝ) + 1) ^ 3 := by
  have h : 1 / 2 ≤ ‖6 * ((n : ℂ) + z) + 1‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    norm_num [Complex.mul_re]
    linarith [(abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt hz)).1, Nat.cast_nonneg (α := ℝ) n]
  have hx : ‖(n : ℂ) + z‖ ≤ (n : ℝ) + 1 := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_natCast]
    linarith
  rw [norm_div]
  apply div_le_of_le_mul₀ (by positivity) (by positivity)
  refine (polynomial_bound _ _ (le_add_of_nonneg_left (Nat.cast_nonneg n)) hx).trans ?_
  calc
    159 * ((n : ℝ) + 1) ^ 3 = 318 * ((n : ℝ) + 1) ^ 3 * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

/-- A summable majorant on the disk of radius `1/12` about zero. -/
theorem majorant
    (hr : ∀ z : ℂ, -(1 / 6 : ℝ) < z.re → Bc (z + 1) = rc z * Bc z)
    (hd : ∀ z : ℂ, -(1 / 6 : ℝ) < z.re → ContinuousAt Bc z) :
    ∃ b : ℕ → ℝ, Summable b ∧
      ∀ (n : ℕ) (z : ℂ), ‖z‖ < 1 / 12 → ‖gc ((n : ℂ) + z)‖ ≤ b n := by
  obtain ⟨C, hC⟩ := geometric_bound hr hd
  have hs := (summable_pow_mul_geometric_of_norm_lt_one 3
    (r := (1 / 2 : ℝ)) (by norm_num)).mul_left (318 * C)
  refine ⟨_, (summable_nat_add_iff 1).2 hs, ?_⟩
  intro n z hz
  refine (norm_mul_le_of_le (quotient_bound n z hz) (hC n z hz)).trans_eq ?_
  push_cast
  ring

end Sun524

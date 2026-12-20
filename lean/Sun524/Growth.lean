import Sun524.NegativeBound
import Sun524.PositiveBound

/-! # Growth of the complex bilateral sum on the central strip -/

open Real
namespace Sun524

private theorem half_growth {f : ℕ → ℂ} {M : ℕ → ℝ} {n N : ℕ} (z : ℂ)
    (hs : Summable M) (hn : n ≤ N)
    (h : ∀ i, ‖f i‖ ≤ M i * (1+|z.im|)^n * exp (2*π*|z.im|)) :
    ‖∑' i, f i‖ ≤ |∑' i, M i| * (1+|z.im|)^N * exp (2*π*|z.im|) := by
  have hb := (hs.mul_right ((1+|z.im|)^n)).mul_right (exp (2*π*|z.im|))
  have hf := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h hb
  refine (norm_tsum_le_tsum_norm hf).trans ((hf.tsum_le_tsum h hb).trans ?_)
  rw [tsum_mul_right, tsum_mul_right]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (le_abs_self _) (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) hn)
      (by positivity) (abs_nonneg _)) (exp_pos _).le

/-- The two halves share the same exponential bound. The larger polynomial
degree suffices after adding their majorants and bounding the prefactor. -/
theorem bilateral_growth :
    ∃ (C : ℝ) (N : ℕ), ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 →
      ‖bilateral z‖ ≤ C * (1 + |z.im|)^N * Real.exp (2*Real.pi*|z.im|) := by
  obtain ⟨P, p, hP, hp⟩ := vp_bound (1/2) (by norm_num) (by norm_num)
  obtain ⟨Q, q, hQ, hq⟩ := vn_bound (1/2) (by norm_num) (by norm_num)
  obtain ⟨A, hA, ha⟩ := Ac_bound
  refine ⟨A * (|∑' k, P k| + |∑' k, Q k|), max p q, ?_⟩
  intro z hz hz'
  have hl : 1/2 ≤ z.re := by linarith
  have hu : z.re ≤ 3 := by linarith
  have hp' := half_growth (f := vp z) z hP (le_max_left p q) (fun k => hp k z hl hu)
  have hq' := half_growth (f := vn z) z hQ (le_max_right p q) (fun k => hq k z hl hu)
  rw [bilateral, norm_mul]
  refine (mul_le_mul (ha z hz hz') ((norm_add_le _ _).trans (add_le_add hp' hq'))
    (norm_nonneg _) hA.le).trans ?_
  exact le_of_eq (by ring)

end Sun524

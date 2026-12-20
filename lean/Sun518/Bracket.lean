import Sun518.Defs

/-! # Uniform estimate for a corrected exponential factor

The constant part of the expression cancels. Each of the three remaining
terms contains a factor bounded by a constant times the reciprocal of `x`.
-/

namespace Sun518

theorem bracket_bound (K D : ℝ) (hK : 0 < K) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x c a q : ℝ) (w d : ℂ),
      1 ≤ x → |c| ≤ 8 → |a+c| ≤ K/x → 0 ≤ q → q ≤ K/x →
      ‖w‖ ≤ K/x → ‖d-1‖ ≤ D*q →
      ‖(c:ℂ) + Complex.exp w * (a:ℂ) * d‖ ≤ C/x := by
  refine ⟨K + K * Real.exp K * (K+8) + Real.exp K * (K+8) * (D*K), by positivity, ?_⟩
  intro x c a q w d hx hc ha _ hq hw hd
  have hx₀ : 0 < x := by linarith
  have hk := div_le_self hK.le hx
  have he := Real.exp_le_exp.mpr (hw.trans hk)
  have h₁ := (Complex.norm_exp_le_exp_norm w).trans he
  have h₂ : ‖Complex.exp w - 1‖ ≤ K/x * Real.exp K := by
    have h : ‖Complex.exp w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
      simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp w 1
    exact h.trans (mul_le_mul hw he (by positivity) (by positivity))
  have h₃ : ‖(a:ℂ)‖ ≤ K + 8 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hab := abs_sub (a+c) c
    rw [add_sub_cancel_right] at hab
    exact hab.trans (add_le_add (ha.trans hk) hc)
  have h₄ : ‖d-1‖ ≤ D * (K/x) := hd.trans (mul_le_mul_of_nonneg_left hq hD.le)
  have h₀ : ‖((a+c:ℝ):ℂ)‖ ≤ K/x := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact ha
  rw [show (c:ℂ) + Complex.exp w * (a:ℂ) * d =
    ((a+c:ℝ):ℂ) + (Complex.exp w - 1) * (a:ℂ) + Complex.exp w * (a:ℂ) * (d-1)
    by push_cast; ring]
  refine (norm_add_le_of_le (norm_add_le_of_le h₀ (norm_mul_le_of_le h₂ h₃))
    (norm_mul_le_of_le (norm_mul_le_of_le h₁ h₃) h₄)).trans_eq ?_
  ring

end Sun518

import Sun524.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! # The shift and regularity of the gamma quotient

We pair consecutive applications of the gamma recurrence, so all shifts
follow directly from the original gamma quotient.
-/

namespace Sun524

open Complex

private theorem gamma_double_step (w : ℂ) (hw : -(1/2:ℝ) < w.re) :
    Gamma (2*(w+1)+1) = 4 * (w+1/2) * (w+1) * Gamma (2*w+1) := by
  rw [show 2*(w+1)+1 = 2*w+1+1+1 by ring,
    Gamma_add_one _ (ne_zero_of_re_pos (by simp [mul_re]; linarith)),
    Gamma_add_one _ (ne_zero_of_re_pos (by simp [mul_re]; linarith))]
  ring

/-- One unit shift of the original gamma quotient. -/
theorem Bc_shift (z : ℂ) (hz : -(1/6:ℝ) < z.re) : Bc (z+1) = rc z * Bc z := by
  unfold Bc rc
  rw [gamma_double_step z (by linarith), cpow_add _ _ (by norm_num : (256 : ℂ) ≠ 0), cpow_one,
    show 3*(z+1) = 3*z+1+1+1 by ring, show 6*(z+1) = 2*(3*z+1+1+1) by ring,
    show 6*z = 2*(3*z) by ring,
    gamma_double_step (3*z+1+1) (by simp [mul_re]; linarith),
    gamma_double_step (3*z+1) (by simp [mul_re]; linarith),
    gamma_double_step (3*z) (by simp [mul_re]; linarith)]
  obtain ⟨h₀, h₁, h₂, h₃⟩ :
      z+1 ≠ 0 ∧ 3*z+1 ≠ 0 ∧ 3*z+1+1 ≠ 0 ∧ 3*z+1+1+1 ≠ 0 := by
    repeat' first | constructor | apply ne_zero_of_re_pos | (simp [mul_re]; linarith)
  rw [Gamma_add_one _ h₀, Gamma_add_one _ h₃, Gamma_add_one _ h₂, Gamma_add_one _ h₁,
    show 3*z+1+1+1/2 = 3*z+5/2 by ring, show 3*z+1+1/2 = 3*z+3/2 by ring]
  -- Keep the high powers unexpanded and cancel the common factors explicitly.
  generalize z+1 = a, z+1/2 = s at h₀ ⊢
  conv_rhs =>
    rw [div_mul_div_comm, ← mul_div_mul_left _ _
      (show 4^7 * a^8 * (3*z+1) * (3*z+1+1) * (3*z+1+1+1) ≠ 0 by
        simp [h₀, h₁, h₂, h₃])]
  congr 1 <;> ring

theorem Bc_diff (z : ℂ) (hz : -(1/6:ℝ) < z.re) : DifferentiableAt ℂ Bc z := by
  unfold Bc
  have hd : 256 ^ z * Gamma (z+1)^13 * Gamma (6*z+1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (by norm_num)))
      (pow_ne_zero _ (Gamma_ne_zero_of_re_pos (by simp; linarith))))
      (Gamma_ne_zero_of_re_pos (by simp [mul_re]; linarith))
  fun_prop (disch := first | exact hd | exact Or.inl (by norm_num) |
    intro n hn
    have h := congrArg Complex.re hn
    simp [mul_re] at h
    linarith [Nat.cast_nonneg (α := ℝ) n])

theorem Bc_cont (z : ℂ) (hz : -(1/6:ℝ) < z.re) : ContinuousAt Bc z :=
  (Bc_diff z hz).continuousAt

theorem gc_diff (z : ℂ) (hz : -(1/6:ℝ) < z.re) : DifferentiableAt ℂ gc z :=
  DifferentiableAt.mul
    (DifferentiableAt.div (c := Pc) (d := fun w : ℂ => 6*w+1)
      (by unfold Pc; fun_prop) (by fun_prop) (ne_zero_of_re_pos (by simp [mul_re]; linarith)))
    (Bc_diff z hz)

theorem Bc_real (x : ℝ) : Bc (x : ℂ) = (B x : ℂ) := by
  simp [Bc, B, ← Gamma_ofReal, ofReal_cpow (by norm_num : (0 : ℝ) ≤ 256)]

theorem gc_real (x : ℝ) : gc (x : ℂ) = (g x : ℂ) := by
  simp [gc, g, Pc, P, Bc_real]

theorem B_shift (x : ℝ) (hx : -(1/6:ℝ) < x) : B (x+1) = r x * B x := by
  apply ofReal_injective
  simpa [r, rc, ← Bc_real] using Bc_shift (x : ℂ) hx

end Sun524

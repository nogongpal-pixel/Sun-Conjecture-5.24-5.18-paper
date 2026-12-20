import Sun518.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! # The shift and regularity of the Almkvist–Guillera gamma quotient -/

noncomputable section
namespace Sun518

open Complex

/-- The rational function giving the ratio of consecutive gamma quotients. -/
def rc (z : ℂ) : ℂ :=
  (3 / 5) ^ 6 * ((z + 1 / 6) * (z + 2 / 6) * (z + 3 / 6) * (z + 4 / 6) * (z + 5 / 6)) /
    (z + 1) ^ 5

theorem Bc_shift (z : ℂ) (hz : -(1/6:ℝ) < z.re) : Bc (z+1) = rc z * Bc z := by
  unfold Bc rc
  rw [show 6*(z+1)+1 = 6*z+1+1+1+1+1+1+1 by ring,
    show 6*(z+1) = 6*z+(↑(6:ℕ) : ℂ) by push_cast; ring,
    cpow_add _ _ (by norm_num : (10 : ℂ) ≠ 0), cpow_natCast]
  iterate 6 rw [Gamma_add_one _ (ne_zero_of_re_pos (by simp [mul_re]; linarith))]
  have h₀ : z+1 ≠ 0 := ne_zero_of_re_pos (by simp; linarith)
  rw [Gamma_add_one _ h₀, div_mul_div_comm]
  conv_rhs => rw [← mul_div_mul_left _ _
    (show (10:ℂ)^6 * (z+1) ≠ 0 by simp [h₀])]
  congr 1 <;> ring

theorem Bc_diff (z : ℂ) (hz : -(1/6:ℝ) < z.re) : DifferentiableAt ℂ Bc z := by
  unfold Bc
  have hd : 10 ^ (6*z) * Gamma (z+1)^6 ≠ 0 :=
    mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (by norm_num)))
      (pow_ne_zero _ (Gamma_ne_zero_of_re_pos (by simp; linarith)))
  fun_prop (disch := first | exact hd | exact Or.inl (by norm_num) |
    intro n hn
    have h := congrArg Complex.re hn
    simp [mul_re] at h
    linarith [Nat.cast_nonneg (α := ℝ) n])

theorem Bc_cont (z : ℂ) (hz : -(1/6:ℝ) < z.re) : ContinuousAt Bc z :=
  (Bc_diff z hz).continuousAt

theorem gc_diff (z : ℂ) (hz : -(1/6:ℝ) < z.re) : DifferentiableAt ℂ gc z :=
  DifferentiableAt.mul
    (by unfold Pc; fun_prop) (Bc_diff z hz)

theorem Bc_real (x : ℝ) : Bc (x : ℂ) = (B x : ℂ) := by
  simp [Bc, B, ← Gamma_ofReal, ofReal_cpow (by norm_num : (0 : ℝ) ≤ 10)]

theorem gc_real (x : ℝ) : gc (x : ℂ) = (g x : ℂ) := by
  simp [gc, g, Pc, P, Bc_real]

end Sun518

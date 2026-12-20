import Sun518.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! # A summable bound for the normalized coefficients on a complex disk -/

noncomputable section
namespace Sun518

open Complex

private def JC (z : ℂ) := Gamma (6*z+1) / (Gamma (3*z+1) * Gamma (z+1)^3)

def bC (z : ℂ) (n : ℕ) : ℂ :=
  JC ((n:ℂ) + z) / (1728^((n:ℂ) + z) * JC z)

theorem bC_real (t : ℝ) (_ht : -(1/16:ℝ) < t) (n : ℕ) : bC t n = (b t n : ℂ) := by
  simp [bC, JC, b, a, J, ← Gamma_ofReal, ofReal_cpow (by norm_num : (0 : ℝ) ≤ 1728)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem JC_ne_zero (z : ℂ) (hz : -(1/6:ℝ) < z.re) : JC z ≠ 0 := by
  unfold JC
  exact div_ne_zero (Gamma_ne_zero_of_re_pos (by simp [mul_re]; linarith))
    (mul_ne_zero (Gamma_ne_zero_of_re_pos (by simp [mul_re]; linarith))
      (pow_ne_zero _ (Gamma_ne_zero_of_re_pos (by simp; linarith))))

private theorem JC_diff (z : ℂ) (hz : -(1/6:ℝ) < z.re) : DifferentiableAt ℂ JC z := by
  unfold JC
  have hd : Gamma (3*z+1) * Gamma (z+1)^3 ≠ 0 :=
    mul_ne_zero (Gamma_ne_zero_of_re_pos (by simp [mul_re]; linarith))
      (pow_ne_zero _ (Gamma_ne_zero_of_re_pos (by simp; linarith)))
  fun_prop (disch := first | exact hd |
    intro n hn
    have h := congrArg Complex.re hn
    simp [mul_re] at h
    linarith [Nat.cast_nonneg (α := ℝ) n])

private theorem re_lower {z : ℂ} (hz : ‖z‖ < 1/16) : -(1/6:ℝ) < z.re := by
  linarith [(abs_le.mp (Complex.abs_re_le_norm z)).1]

private theorem re_lower_add (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1/16) :
    -(1/6:ℝ) < ((n:ℂ)+z).re := by
  simp only [Complex.add_re, Complex.natCast_re]
  linarith [re_lower hz, Nat.cast_nonneg (α := ℝ) n]

theorem bC_diff (n : ℕ) (z : ℂ) (hz : ‖z‖ < 1/16) :
    DifferentiableAt ℂ (fun w => bC w n) z := by
  unfold bC
  exact ((JC_diff _ (re_lower_add n hz)).comp z
    (differentiableAt_id.const_add (n:ℂ))).div
    ((show DifferentiableAt ℂ (fun w => (1728:ℂ)^((n:ℂ)+w)) z by
      fun_prop (disch := exact Or.inl (by norm_num))).mul (JC_diff _ (re_lower hz)))
    (mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (by norm_num))) (JC_ne_zero _ (re_lower hz)))

private theorem JC_shift (z : ℂ) (hz : -(1/6:ℝ) < z.re) :
    JC (z+1) = 1728 * ((z+1/6)*(z+1/2)*(z+5/6)) / (z+1)^3 * JC z := by
  unfold JC
  rw [show 6*(z+1)+1 = 6*z+1+1+1+1+1+1+1 by ring,
    show 3*(z+1)+1 = 3*z+1+1+1+1 by ring]
  iterate 6 rw [Gamma_add_one _ (ne_zero_of_re_pos (by simp [mul_re]; linarith))]
  obtain ⟨h₀, h₁, h₂, h₃⟩ :
      z+1 ≠ 0 ∧ 3*z+1 ≠ 0 ∧ 3*z+1+1 ≠ 0 ∧ 3*z+1+1+1 ≠ 0 := by
    repeat' first | constructor | apply ne_zero_of_re_pos | (simp [mul_re]; linarith)
  rw [Gamma_add_one _ h₀, Gamma_add_one _ h₃, Gamma_add_one _ h₂, Gamma_add_one _ h₁,
    div_mul_div_comm]
  conv_rhs => rw [← mul_div_mul_left _ _
    (show (3*z+1) * (3*z+1+1) * (3*z+1+1+1) ≠ 0 by simp [h₁, h₂, h₃])]
  congr 1 <;> ring

theorem bC_shift (z : ℂ) (hz : ‖z‖ < 1/16) (n : ℕ) :
    bC z (n+1) = (((n:ℂ)+z+1/6)*((n:ℂ)+z+1/2)*((n:ℂ)+z+5/6)) /
      ((n:ℂ)+z+1)^3 * bC z n := by
  rw [bC, bC, Nat.cast_succ, add_right_comm (n:ℂ) 1 z, JC_shift _ (re_lower_add n hz),
    cpow_add _ _ (by norm_num : (1728:ℂ) ≠ 0), cpow_one]
  rw [mul_div_assoc (1728:ℂ), mul_assoc (1728:ℂ), mul_comm ((1728:ℂ)^_), mul_assoc _ _ (JC z),
    mul_div_mul_left _ _ (by norm_num : (1728:ℂ) ≠ 0), mul_div_assoc]

private def upperRatio (x : ℝ) := A (x + 1/16) / (x + 15/16)^3

private theorem upperRatio_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ upperRatio x := by
  unfold upperRatio A
  positivity

private theorem step_bound (n : ℕ) (z : ℂ) (hz : ‖z‖ < 1/16) :
    ‖bC z (n+1)‖ ≤ upperRatio n * ‖bC z n‖ := by
  have hu : ‖(n:ℂ)+z‖ ≤ (n:ℝ)+1/16 := by
    simpa using norm_add_le_of_le (Complex.norm_natCast n).le hz.le
  have hl : (n:ℝ)+15/16 ≤ ‖(n:ℂ)+z+1‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
    linarith [(abs_le.mp (Complex.abs_re_le_norm z)).1]
  simp only [bC_shift z hz n, norm_mul, norm_div, norm_pow, upperRatio, A]
  gcongr <;> exact norm_add_le_of_le hu (by norm_num [norm_div])

/-- The gap of `1/16` yields a telescoping majorant. -/
private theorem upperRatio_decay (x : ℝ) (hx : 0 ≤ x) :
    (x+2) * upperRatio x ≤ x+15/16 := by
  rw [upperRatio, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  unfold A
  linarith [sq_nonneg x, pow_nonneg hx 3]

private def upper (D : ℝ) : ℕ → ℝ
  | 0 => D
  | n+1 => upperRatio n * upper D n

private theorem summable_upper (D : ℝ) (hD : 0 ≤ D) : Summable (upper D) := by
  have h (n : ℕ) : 0 ≤ upper D n := by
    induction n with
    | zero => exact hD
    | succ n ih => exact mul_nonneg (upperRatio_nonneg _ (by positivity)) ih
  refine summable_of_sum_range_le (c := 16*D) h fun N => ?_
  suffices ∑ i ∈ Finset.range N, upper D i ≤ 16*(D - ((N:ℝ)+1)*upper D N) from
    this.trans (mul_le_mul_of_nonneg_left (sub_le_self _
      (mul_nonneg (by positivity) (h N))) (by norm_num))
  induction N with
  | zero => simp [upper]
  | succ n ih =>
    rw [Finset.sum_range_succ, upper, Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_right (upperRatio_decay _ (Nat.cast_nonneg n)) (h n)]

theorem bC_zero (z : ℂ) (hz : ‖z‖ < 1/16) : bC z 0 = (1728:ℂ)^(-z) := by
  rw [bC, Nat.cast_zero, zero_add, cpow_neg, mul_comm, ← div_div, div_self (JC_ne_zero _ (re_lower hz)), one_div]

theorem bC_bound : ∃ d : ℕ → ℝ, Summable d ∧
    ∀ (n : ℕ) (z : ℂ), ‖z‖ < 1/16 → ‖bC z n‖ ≤ d n := by
  refine ⟨_, summable_upper 1728 (by norm_num), fun n z hz => ?_⟩
  induction n with
  | succ n ih =>
    exact (step_bound n z hz).trans
      (mul_le_mul_of_nonneg_left ih (upperRatio_nonneg _ (by positivity)))
  | zero =>
    rw [bC_zero z hz, upper, ← ofReal_ofNat, norm_cpow_eq_rpow_re_of_pos (by norm_num),
      Complex.neg_re]
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 1728)
      (show -z.re ≤ 1 by linarith [re_lower hz])

end Sun518

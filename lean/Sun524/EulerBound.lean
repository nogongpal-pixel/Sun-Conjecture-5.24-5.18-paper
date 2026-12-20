import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A finite-product bound on the imaginary axis -/

namespace Sun524

open Filter Real Finset
open scoped Topology

private theorem euler_sinh (y : ℝ) :
    Tendsto (fun n : ℕ => π*y * ∏ j ∈ range n, (1 + y^2 / ((j : ℝ)+1)^2))
      atTop (𝓝 (sinh (π*y))) := by
  have h := (Complex.continuous_im.tendsto _).comp
    (Complex.tendsto_euler_sin_prod ((y : ℂ) * Complex.I))
  rw [← mul_assoc, ← Complex.ofReal_mul, Complex.sin_mul_I, Complex.mul_I_im,
    Complex.sinh_ofReal_re] at h
  refine h.congr (fun n => ?_)
  have he : (∏ j ∈ range n, (1 - ((y : ℂ)*Complex.I)^2 / ((j : ℂ)+1)^2)) =
      ((∏ j ∈ range n, (1 + y^2 / ((j : ℝ)+1)^2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [mul_pow, Complex.I_sq, mul_neg_one, neg_div, sub_neg_eq_add]
    push_cast
    rfl
  rw [Function.comp_apply, he,
    Complex.mul_im, Complex.ofReal_im, mul_zero, zero_add, Complex.ofReal_re, Complex.mul_I_im, Complex.ofReal_re]

private theorem sinh_upper (z : ℝ) : sinh z ≤ z * exp z := by
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-2*z)) (exp_pos z).le
  rw [← exp_add, show -2*z+z = -z by ring] at he
  rw [sinh_eq]
  linarith

/-- Euler's sine product on the imaginary axis bounds every partial product. -/
theorem euler_product_bound (y : ℝ) (n : ℕ) :
    (∏ j ∈ Finset.range n, (1+y^2/((j : ℝ)+1)^2)) ≤ Real.exp (Real.pi * |y|) := by
  by_cases hy : y = 0
  · simp [hy]
  have hpos := mul_pos pi_pos (abs_pos.mpr hy)
  have he := euler_sinh |y|
  simp only [sq_abs] at he
  apply le_of_mul_le_mul_left _ hpos
  refine le_trans (ge_of_tendsto he ?_) (sinh_upper _)
  filter_upwards [eventually_ge_atTop n] with m hm
  apply mul_le_mul_of_nonneg_left _ hpos.le
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    rw [prod_range_succ]
    refine ih.trans (le_mul_of_one_le_right (prod_nonneg fun _ _ => by positivity) ?_)
    exact le_add_of_nonneg_right (by positivity)

end Sun524

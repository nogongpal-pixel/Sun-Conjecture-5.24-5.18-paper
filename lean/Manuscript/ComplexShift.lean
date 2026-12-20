import Manuscript.ComplexShiftDefs
import Sun518.Beta
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # Uniform control of the normalized series for complex shifts -/

open Complex
namespace Sun518.MS

private theorem re_lower (z : ℂ) (hz : ‖z‖ < 1/6) (n : ℕ) :
    -(1/6:ℝ) < ((n:ℂ)+z).re := by
  simp only [add_re, natCast_re]
  linarith [(abs_le.mp (abs_re_le_norm z)).1, Nat.cast_nonneg (α := ℝ) n]

theorem coeff_step_norm (z : ℂ) (hz : ‖z‖ < 1/6) (n : ℕ) :
    ‖coeff z (n+1)‖ ≤ ‖coeff z n‖ := by
  have h (w : ℂ) (hw : w.im = 0) (hlo : 1/6 ≤ w.re) (hhi : w.re ≤ 1) :
      ‖(n:ℂ)+z+w‖ ≤ ‖(n:ℂ)+z+1‖ := by
    have hr := re_lower z hz n
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp [Complex.sq_norm, Complex.normSq_apply, hw] at hr ⊢
    exact mul_self_le_mul_self (by linarith) (by linarith)
  rw [coeff, norm_mul, norm_div, norm_pow]
  refine mul_le_of_le_one_left (norm_nonneg _)
    (div_le_of_le_mul₀ (by positivity) (by norm_num) ?_)
  rw [one_mul, pow_succ, sq, norm_mul, norm_mul]
  gcongr <;> apply h <;> norm_num

theorem coeff_norm_le (z : ℂ) (hz : ‖z‖ < 1/6) (n : ℕ) : ‖coeff z n‖ ≤ 1 := by
  induction n with
  | zero => simp [coeff]
  | succ n ih => exact (coeff_step_norm z hz n).trans ih

private theorem term_bound (z : ℂ) (hz : ‖z‖ < 1/8) (q : ℝ) (hq : 0 < q) (n : ℕ) :
    ‖coeff z n * (q:ℂ)^n‖ ≤ q^n := by
  simpa [norm_pow, norm_real, Real.norm_of_nonneg hq.le] using
    norm_mul_le_of_le (coeff_norm_le z (by linarith) n) (le_refl ‖(q:ℂ)^n‖)

theorem T_bound (z : ℂ) (hz : ‖z‖ < 1/8) (q : ℝ) (hq : 0 < q) (hq' : q ≤ u) :
    ‖T z q - 1‖ ≤ 2*q := by
  have h₁ := hasSum_geometric_of_lt_one hq.le (hq'.trans_lt (by norm_num [u]))
  have h₂ := Summable.of_norm_bounded h₁.summable (term_bound z hz q hq)
  rw [T, h₂.tsum_eq_zero_add, coeff, pow_zero, mul_one, add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm ((summable_nat_add_iff 1).2 h₂).norm).trans
    ((((summable_nat_add_iff 1).2 h₂).norm.tsum_le_tsum
      (fun n => term_bound z hz q hq (n+1)) ((summable_nat_add_iff 1).2 h₁.summable)).trans ?_)
  simp only [pow_succ, tsum_mul_right, h₁.tsum_eq]
  exact mul_le_mul_of_nonneg_right
    ((inv_le_comm₀ (by unfold u at hq'; linarith) (by norm_num)).mpr
      (by unfold u at hq'; norm_num; linarith)) hq.le

theorem coeff_diff (z : ℂ) (hz : ‖z‖ < 1/6) (n : ℕ) :
    DifferentiableAt ℂ (fun y => coeff y n) z := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    have hn : ((n:ℂ)+z+1)^3 ≠ 0 := pow_ne_zero _ (ne_zero_of_re_pos (by
      rw [add_re, one_re]
      linarith [re_lower z hz n]))
    simp only [coeff]
    fun_prop (disch := exact hn)

theorem Fc_diff (z : ℂ) (hz : ‖z‖ < 1/8) (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
    DifferentiableAt ℂ (fun y => Fc y q) z := by
  have ho : IsOpen {y : ℂ | ‖y‖ < 1/8} := isOpen_lt continuous_norm continuous_const
  have hd := Complex.differentiableOn_tsum_of_summable_norm
    (F := fun n y => coeff y n * (q:ℂ)^n) (summable_geometric_of_lt_one hq.le hq')
    (fun n y hy => ((coeff_diff y ((show ‖y‖ < 1/8 from hy).trans (by norm_num)) n).mul_const _).differentiableWithinAt) ho
    (fun n y hy => term_bound y hy q hq n)
  exact DifferentiableAt.mul
    (show DifferentiableAt ℂ (fun y => exp (y * L q)) z by fun_prop)
    (hd.differentiableAt (ho.mem_nhds hz))

theorem Fc_real (t q : ℝ) (ht : 0 < t) (_ht' : t < 1/8) (hq : 0 < q) (_hq' : q < 1) :
    Fc t q = (F t q : ℂ) := by
  rw [Fc, T, F, ← tsum_mul_left, ofReal_tsum]
  refine tsum_congr fun n => ?_
  induction n with
  | zero => simp [coeff, w_zero t q ht.le hq]
  | succ n ih =>
    have hn : w t q (n+1) = q * A (n+t) * w t q n / ((n:ℝ)+t+1)^3 := by
      rw [eq_div_iff (by positivity), mul_comm, w_rec t q ht.le hq]
    rw [hn, coeff, pow_succ (q:ℂ), A, ofReal_div, ofReal_mul, ← ih]
    push_cast
    ring

end Sun518.MS

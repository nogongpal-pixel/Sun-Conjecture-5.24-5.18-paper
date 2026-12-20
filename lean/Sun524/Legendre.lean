import Sun524.MDefs
import Sun524.Initial
import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! # The finite part at zero and the odd Legendre moments

A finite identity for harmonic sums and the Leibniz partial sums evaluates
the change in subtraction term when passing to the Legendre moments.
-/

noncomputable section
open Filter Finset Real
open scoped Topology

namespace Sun524

/-- The regularized odd Legendre moment identity, indexed by `m = k + 1`. -/
def LegendreIdentity : Prop :=
  HasSum (fun k : ℕ =>
    let m := (k : ℝ) + 1
    (2 * m - 1 / 2) * Gamma m ^ 4 / Gamma (m + 1 / 2) ^ 4 - 2 / (m - 1 / 4))
    (π - 28 * zeta3 / π ^ 2)

private def deltaH (n : ℕ) : ℝ := (harmonic (2 * n) : ℝ) - harmonic n

private def leibnizSum (n : ℕ) : ℝ :=
  ∑ i ∈ range n, (-1 : ℝ) ^ i / (2 * i + 1)

private theorem double_atTop : Tendsto (fun n : ℕ => 2 * n) atTop atTop := by
  exact tendsto_atTop_mono (fun n => show n ≤ 2 * n by omega) tendsto_id

private theorem deltaH_limit : Tendsto deltaH atTop (𝓝 (log 2)) := harmonic_doubling

private theorem deltaH_step (n : ℕ) :
    deltaH (n + 1) = deltaH n + 1 / (2 * (n : ℝ) + 1) - (1 / 2) / (n + 1) := by
  unfold deltaH
  rw [mul_add, mul_one, harmonic_succ, harmonic_succ, harmonic_succ]
  push_cast
  rw [show 2 * (n : ℝ) + 1 + 1 = 2 * (n + 1) by ring, mul_inv]
  ring

private theorem leibniz_step (n : ℕ) :
    leibnizSum (2 * (n + 1)) = leibnizSum (2 * n) +
      1 / (4 * (n : ℝ) + 1) - 1 / (4 * n + 3) := by
  unfold leibnizSum
  rw [mul_add, mul_one, sum_range_succ, sum_range_succ, pow_succ, pow_mul]
  push_cast
  norm_num
  ring

private theorem quarter_partial (n : ℕ) :
    ∑ k ∈ range n, (2 / ((k : ℝ) + 1 - 1 / 4) - 2 / (k + 1)) =
      4 * deltaH (2 * n) + 2 * deltaH n - 4 * leibnizSum (2 * n) := by
  induction n
  · simp [deltaH, leibnizSum]
  rename_i n ih
  rw [sum_range_succ, ih, leibniz_step, mul_add, mul_one, deltaH_step, deltaH_step, deltaH_step]
  push_cast
  rw [show 2 * (n : ℝ) + 1 + 1 = 2 * (n + 1) by ring,
    show (n : ℝ) + 1 - 1 / 4 = (4 * n + 3) / 4 by ring]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- The change in the subtraction term for the odd Legendre moments. -/
theorem quarter_shift :
    HasSum (fun k : ℕ => 2 / ((k : ℝ) + 1 - 1 / 4) - 2 / (k + 1))
      (6 * log 2 - π) := by
  have hn (k : ℕ) : 0 ≤ 2 / ((k : ℝ) + 1 - 1 / 4) - 2 / (k + 1) := by
    apply sub_nonneg.mpr
    exact div_le_div_of_nonneg_left (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)
  rw [hasSum_iff_tendsto_nat_of_nonneg hn]
  simp_rw [quarter_partial]
  have hp : Tendsto leibnizSum atTop (𝓝 (π / 4)) := Real.tendsto_sum_pi_div_four
  have h := (((deltaH_limit.comp double_atTop).const_mul 4).add
    (deltaH_limit.const_mul 2)).sub ((hp.comp double_atTop).const_mul 4)
  convert h using 2
  ring

private theorem poch_gamma_pos (a : ℝ) (ha : 0 < a) (k : ℕ) :
    poch a k = Gamma (a + k) / Gamma a := by
  induction k
  · simp [poch, (Gamma_pos_of_pos ha).ne']
  rename_i k ih
  unfold poch at *
  rw [prod_range_succ, ih, Nat.cast_succ, ← add_assoc, Gamma_add_one (by positivity)]
  ring

private theorem regTerm_zero (k : ℕ) :
    regTerm 0 k = π ^ 2 *
      ((2 * ((k : ℝ) + 1) - 1 / 2) * Gamma (k + 1) ^ 4 / Gamma (k + 1 + 1 / 2) ^ 4 -
        2 / (k + 1)) := by
  simp only [regTerm, mTerm, sub_zero, mul_zero, add_zero, Real.rpow_one, Gamma_one, one_pow,
    div_one, poch_gamma_pos 1 (by norm_num), poch_gamma_pos (1 / 2) (by norm_num),
    Gamma_one_half_eq, Nat.cast_succ]
  rw [add_comm (1 : ℝ) (k : ℝ), add_comm (1 / 2 : ℝ) _, div_div_eq_mul_div, div_pow, mul_pow,
    show √π ^ 4 = π ^ 2 by rw [show 4 = 2 * 2 by rfl, pow_mul, sq_sqrt pi_pos.le]]
  ring

/-- The Legendre identity gives the required finite part at zero. -/
theorem reg_value (h : LegendreIdentity) :
    regSum 0 = 6 * π ^ 2 * log 2 - 28 * zeta3 := by
  unfold LegendreIdentity at h
  refine HasSum.tsum_eq (f := regTerm 0) ?_
  convert ((h.add quarter_shift).mul_left (π ^ 2)) using 1
  · funext k
    rw [regTerm_zero]
    ring
  field_simp
  ring

end Sun524

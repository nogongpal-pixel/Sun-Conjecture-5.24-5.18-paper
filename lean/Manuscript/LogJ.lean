import Sun518.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.NumberTheory.ZetaValues

/-! # The complete convergent logarithmic expansion of J

Euler's limit formula combines the logarithms before passage to the
limit. The linear terms cancel, so the double series is dominated by
a product of two absolutely convergent series.
-/

noncomputable section
open Real Filter Topology Finset
namespace Sun518.MS

private def logTerm (x : ℝ) : ℝ :=
  -log (1+6*x) + log (1+3*x) + 3*log (1+x)

private theorem logTerm_div (t : ℝ) (ht : |t| < 1/6) (k : ℕ) :
    logTerm (t / ↑(k+1)) =
      -log (6*t+1+k) - 3*log (1+k) + log (3*t+1+k) + 3*log (t+1+k) := by
  have h (x : ℝ) (hx : 0 < x+1) :
      log (1+x/((k:ℝ)+1)) = log (x+1+k) - log (1+k) := by
    rw [← log_div (add_pos_of_pos_of_nonneg hx (Nat.cast_nonneg _)).ne' (by positivity)]
    congr 1
    field_simp
    ring
  have ht₀ := (abs_lt.mp ht).1
  unfold logTerm
  rw [Nat.cast_add, Nat.cast_one, ← mul_div_assoc, ← mul_div_assoc,
    h _ (by linarith), h _ (by linarith), h _ (by linarith)]
  ring

open Real.BohrMollerup in
private theorem tendsto_logJ (t : ℝ) (ht : |t| < 1/6) :
    Tendsto (fun n : ℕ => ∑ k ∈ range (n+2), logTerm (t/k))
      atTop (𝓝 (log (J t))) := by
  have ht₀ := (abs_lt.mp ht).1
  have h₆ := tendsto_log_gamma (show 0 < 6*t+1 by linarith)
  have h₃ := tendsto_log_gamma (show 0 < 3*t+1 by linarith)
  have h₁ := tendsto_log_gamma (show 0 < t+1 by linarith)
  have h₀ := tendsto_log_gamma (show (0:ℝ) < 1 by norm_num)
  have h := ((h₆.add (h₀.const_mul 3)).sub h₃).sub (h₁.const_mul 3)
  rw [J, log_div (Gamma_pos_of_pos (by linarith)).ne'
    (mul_pos (Gamma_pos_of_pos (by linarith))
      (pow_pos (Gamma_pos_of_pos (by linarith)) _)).ne',
    log_mul (Gamma_pos_of_pos (by linarith)).ne'
      (pow_pos (Gamma_pos_of_pos (by linarith)) _).ne',
    log_pow, Nat.cast_ofNat, ← sub_sub]
  rw [Gamma_one, log_one, mul_zero, add_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [show n + 2 = n + 1 + 1 by rfl, sum_range_succ']
  simp only [logGammaSeq, logTerm_div t ht, sum_add_distrib, sum_sub_distrib, sum_neg_distrib,
    ← mul_sum, Nat.cast_zero, div_zero, show logTerm 0 = 0 by simp [logTerm]]
  ring

private def powerTerm (x : ℝ) (k : ℕ) : ℝ :=
  (-1:ℝ)^k / (k:ℝ) * (6^k - 3^k - 3) * x^k

private theorem logTerm_series (x : ℝ) (hx : |x| < 1/6) :
    HasSum (fun m : ℕ => powerTerm x (m+2)) (logTerm x) := by
  have hs (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 6) :=
    hasSum_pow_div_log_of_abs_lt_one (x := -(a*x))
      (by rw [abs_neg, abs_mul, abs_of_nonneg ha]; nlinarith [abs_nonneg x])
  have hh := ((hs 6 (by norm_num) le_rfl).sub (hs 3 (by norm_num) (by norm_num))).sub
    ((hs 1 zero_le_one (by norm_num)).mul_left 3)
  have h₁ : HasSum (fun m : ℕ => powerTerm x (m+1)) (logTerm x) := by
    simp only [sub_neg_eq_add, one_mul, mul_neg] at hh
    refine hh.congr_fun fun m => ?_
    simp only [powerTerm, Nat.cast_succ, ← neg_one_mul x, ← neg_one_mul (6*x),
      ← neg_one_mul (3*x), mul_pow]
    ring
  simpa only [sum_range_one, show powerTerm x (0+1) = 0 by norm_num [powerTerm], sub_zero]
    using (hasSum_nat_add_iff' 1).mpr h₁

private theorem div_powerTerm (t : ℝ) (m n : ℕ) :
    powerTerm (t / n) (m+2) = powerTerm t (m+2) * (1 / (n:ℝ)^(m+2)) := by
  simp only [powerTerm, div_pow]
  ring

private theorem double_summable (t : ℝ) (ht : |t| < 1/6) :
    Summable (Function.uncurry (fun m n : ℕ => powerTerm (t / n) (m+2))) := by
  have h := (logTerm_series t ht).summable.norm.mul_of_nonneg
    hasSum_zeta_two.summable (fun _ => norm_nonneg _) (fun n => by dsimp; positivity)
  refine Summable.of_norm_bounded h (fun ⟨m, n⟩ => ?_)
  simp only [Function.uncurry_apply_pair, div_powerTerm, norm_mul, Real.norm_of_nonneg
    (show 0 ≤ 1 / (n:ℝ)^(m+2) by positivity)]
  cases n with
  | succ n =>
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by simp) (Nat.le_add_left 2 m))) (norm_nonneg _)
  | zero => simp

private theorem row_sum (t : ℝ) (ht : |t| < 1/6) :
    ∑' (n : ℕ) (m : ℕ), powerTerm (t / n) (m+2) = log (J t) := by
  have h := ((double_summable t ht).comp_injective Prod.swap_injective).prod
  refine tendsto_nhds_unique
    ((h.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)).congr'
      (Eventually.of_forall fun n => ?_)) (tendsto_logJ t ht)
  refine sum_congr rfl fun k _ => (logTerm_series (t/k) ?_).tsum_eq
  cases k with
  | succ k =>
    rw [abs_div, abs_of_nonneg (show 0 ≤ ((k+1:ℕ):ℝ) by positivity)]
    exact (div_le_self (abs_nonneg _) (by simp)).trans_lt ht
  | zero => norm_num

/-- Real zeta values at natural numbers, used only at indices at least two.
As in the Basel sum in mathlib, the term at zero is zero. -/
def zetaNat (k : ℕ) : ℝ := ∑' n : ℕ, 1 / (n:ℝ)^k

/-- Section 7. The summation index is `k = m + 2`. -/
theorem logJ_series (t : ℝ) (ht : |t| < 1/6) :
    HasSum (fun m : ℕ =>
      let k := m+2
      (-1:ℝ)^k * zetaNat k / (k:ℝ) * (6^k - 3^k - 3) * t^k) (log (J t)) := by
  have hh := double_summable t ht
  rw [← row_sum t ht, hh.tsum_comm]
  refine hh.prod.hasSum.congr_fun fun m => ?_
  simp only [Function.uncurry_apply_pair, div_powerTerm, tsum_mul_left, zetaNat]
  rw [powerTerm]
  ring

theorem zetaNat_two : zetaNat 2 = π^2/6 := hasSum_zeta_two.tsum_eq

theorem zetaNat_three : zetaNat 3 = zeta3 := by
  have h := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3)
  simpa [zetaNat, zeta3] using h.tsum_eq_zero_add

private def coeff (k : ℕ) : ℝ :=
  (-1:ℝ)^k * zetaNat k / (k:ℝ) * (6^k - 3^k - 3)

private theorem logJ_tail (t : ℝ) (ht : |t| < 1/6) :
    HasSum (fun m : ℕ => coeff (m+4) * t^(m+4))
      (log (J t) - (2*π^2*t^2 - 62*zeta3*t^3)) := by
  have h : HasSum (fun m : ℕ => coeff (m+2) * t^(m+2)) (log (J t)) := logJ_series t ht
  convert (hasSum_nat_add_iff' 2).mpr h using 1
  norm_num [sum_range_succ, coeff, zetaNat_two, zetaNat_three]
  ring

/-- The explicit cubic truncation, bounded on both sides of zero. -/
theorem logJ_cubic :
    (fun t => log (J t) - (2*π^2*t^2 - 62*zeta3*t^3))
      =O[𝓝 (0:ℝ)] (fun t => t^4) := by
  have hm := ((logJ_tail (1/12) (by norm_num)).summable.norm.mul_right (12^4)).hasSum
  apply Asymptotics.IsBigO.of_bound (∑' m : ℕ, ‖coeff (m+4) * (1/12)^(m+4)‖ * 12^4)
  filter_upwards [continuous_abs.continuousAt.eventually
    (ge_mem_nhds (by norm_num : |(0:ℝ)| < 1/12))] with t ht
  refine (logJ_tail t (by linarith)).norm_le_of_bounded (hm.mul_right _) fun m => ?_
  rw [norm_mul, norm_mul, Real.norm_eq_abs (t ^ (m+4)), abs_pow, pow_add |t|,
    ← mul_assoc, Real.norm_of_nonneg (show 0 ≤ (1/12:ℝ)^(m+4) by positivity)]
  rw [pow_add (1/12:ℝ), mul_assoc _ _ ((12:ℝ)^4), mul_assoc _ _ ((12:ℝ)^4),
    show (1/12:ℝ)^4 * 12^4 = 1 by norm_num, mul_one, Real.norm_eq_abs (t^4), abs_pow]
  gcongr

end Sun518.MS

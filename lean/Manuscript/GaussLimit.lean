import Manuscript.Gauss
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Complex.AbelLimit

/-! # The singular endpoint of the zero-balanced Gauss series

The two rising-factorial ratios have complementary exponents. Their product
therefore gives a finite nonzero limit for the coefficients of `x * deriv H x`.
Use Abel's theorem on the successive differences of these coefficients.
-/

open Filter Topology Real
namespace Sun518.MS

/-- Euler's limit formula with a product of length `k` instead of `k+1`. -/
private theorem gamma_rising (s : ℝ) (hs : ∀ m : ℕ, s ≠ -m) :
    Tendsto (fun k : ℕ => (k : ℝ)^s * k.factorial / ((k : ℝ) * rising s k))
      atTop (𝓝 (Real.Gamma s)) := by
  have h : Tendsto (fun k : ℕ => s / (k : ℝ) + 1) atTop (𝓝 1) := by
    simpa using (tendsto_natCast_atTop_atTop.const_div_atTop s).add_const 1
  have he := (Real.GammaSeq_tendsto_Gamma s).mul h
  rw [mul_one] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have hs' : s + k ≠ 0 := by intro h0; exact hs k (by linarith)
  rw [Real.GammaSeq, Finset.prod_range_succ, rising,
    show s / (k : ℝ) + 1 = (s + k) / k by field_simp,
    div_mul_div_comm, mul_right_comm _ (s + k), mul_comm _ (k : ℝ),
    mul_div_mul_right _ _ hs']

/-- The normalized quotient of two rising factorials converges to the
reciprocal quotient of the corresponding gamma values. -/
private theorem rising_ratio_limit (a b : ℝ)
    (ha : ∀ m : ℕ, a ≠ -m) (hb : ∀ m : ℕ, b ≠ -m) :
    Tendsto (fun k : ℕ => (k : ℝ)^(b - a) * (rising a k / rising b k))
      atTop (𝓝 (Real.Gamma b / Real.Gamma a)) := by
  refine ((gamma_rising b hb).div (gamma_rising a ha) (Real.Gamma_ne_zero ha)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : 0 < (k : ℝ) := by positivity
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  simp only [Pi.div_apply]
  rw [Real.rpow_sub hk', div_div_div_comm,
    mul_div_mul_right _ _ hf, mul_div_mul_left _ _ hk'.ne', div_div_eq_mul_div, mul_div_assoc]

theorem gaussD_limit : Tendsto gaussD atTop (𝓝 (1/(2*π))) := by
  have hp {a : ℝ} (ha : 0 < a) (m : ℕ) : a ≠ -m := by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have h := (rising_ratio_limit (1/6) 1 (hp (by norm_num)) (hp one_pos)).mul
    (rising_ratio_limit (5/6) 1 (hp (by norm_num)) (hp one_pos))
  rw [Gamma_one, div_mul_div_comm, one_mul, show (5/6:ℝ) = 1-1/6 by norm_num,
    Gamma_mul_Gamma_one_sub, show π*(1/6) = π/6 by ring, sin_pi_div_six,
    show π/(1/2) = 2*π by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [mul_mul_mul_comm, ← Real.rpow_add (by positivity : (0:ℝ) < n),
    add_sub_cancel, Real.rpow_one, show (1:ℝ)-1/6 = 5/6 by norm_num]
  rfl

theorem gaussCoeff_limit : Tendsto gaussCoeff atTop (𝓝 0) := by
  refine (gaussD_limit.div_atTop tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn using
    mul_div_cancel_left₀ (gaussCoeff n) (by positivity : (n:ℝ) ≠ 0)

/-- Abel's theorem applied to first differences. -/
private theorem abel_diff (d : ℕ → ℝ) (f : ℝ → ℝ) (L : ℝ)
    (h₀ : d 0 = 0) (hd : Tendsto d atTop (𝓝 L))
    (hf : ∀ x : ℝ, |x| < 1 → HasSum (fun n => d (n+1)*x^n) (f x)) :
    Tendsto (fun x => (1-x)*f x) (𝓝[<] (1:ℝ)) (𝓝 L) := by
  have h₁ : Tendsto (fun n => ∑ i ∈ Finset.range n, (d (i+1)-d i)) atTop (𝓝 L) := by
    simpa only [Finset.sum_range_sub, h₀, sub_zero] using hd
  refine (Real.tendsto_tsum_powerSeries_nhdsWithin_lt h₁).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (by norm_num : (-1:ℝ) < 1))] with x hx hx'
  have h := hf x (abs_lt.mpr ⟨hx', hx⟩)
  have h' : HasSum (fun n => d n * x^n) (x * f x) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [h₀, pow_succ, mul_assoc, mul_comm, mul_left_comm] using h.mul_left x
  simpa only [sub_mul, one_mul] using (h.sub h').tsum_eq

theorem H_deriv_limit :
    Tendsto (fun x => (1-x)*deriv H x) (𝓝[<] (1:ℝ)) (𝓝 (1/(2*π))) :=
  abel_diff gaussD (deriv H) _ (by simp [gaussD]) gaussD_limit H_deriv_sum

theorem H_limit_zero : Tendsto (fun x => (1-x)*H x) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  let d : ℕ → ℝ
    | 0 => 0
    | n+1 => gaussCoeff n
  exact abel_diff d H 0 rfl ((tendsto_add_atTop_iff_nat 1).mp gaussCoeff_limit) H_sum

end Sun518.MS

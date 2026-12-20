import Sun524.WZDefs
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! # Limit of the WZ product at the upper boundary

Euler's limit formula supplies the asymptotic of each quotient of rising
factorials. The first quotient has length `2*k`, so it contributes a separate
power of two after the powers of `k` cancel.
-/

namespace Sun524

open Filter
open scoped Topology

/-- Euler's limit formula with a product of length `k` instead of `k+1`. -/
private theorem gamma_poch (s : ℝ) (hs : ∀ m : ℕ, s ≠ -m) :
    Tendsto (fun k : ℕ => (k : ℝ)^s * k.factorial / ((k : ℝ) * poch s k))
      atTop (𝓝 (Real.Gamma s)) := by
  have h : Tendsto (fun k : ℕ => s / (k : ℝ) + 1) atTop (𝓝 1) := by
    simpa using (tendsto_natCast_atTop_atTop.const_div_atTop s).add_const 1
  have he := (Real.GammaSeq_tendsto_Gamma s).mul h
  rw [mul_one] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have hs' : s + k ≠ 0 := by intro h0; exact hs k (by linarith)
  rw [Real.GammaSeq, Finset.prod_range_succ, poch,
    show s / (k : ℝ) + 1 = (s + k) / k by field_simp,
    div_mul_div_comm, mul_right_comm _ (s + k), mul_comm _ (k : ℝ),
    mul_div_mul_right _ _ hs']

/-- The normalized quotient of two rising factorials converges to the
reciprocal quotient of the corresponding gamma values. -/
theorem poch_ratio_limit (a b : ℝ)
    (ha : ∀ m : ℕ, a ≠ -m) (hb : ∀ m : ℕ, b ≠ -m) :
    Tendsto (fun k : ℕ => (k : ℝ)^(b - a) * (poch a k / poch b k))
      atTop (𝓝 (Real.Gamma b / Real.Gamma a)) := by
  refine ((gamma_poch b hb).div (gamma_poch a ha) (Real.Gamma_ne_zero ha)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : 0 < (k : ℝ) := by positivity
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  simp only [Pi.div_apply]
  rw [Real.rpow_sub hk', div_div_div_comm,
    mul_div_mul_right _ _ hf, mul_div_mul_left _ _ hk'.ne', div_div_eq_mul_div, mul_div_assoc]

private theorem power_product (x : ℝ) (k : ℕ) (hk : 0 < k) :
    (2 : ℝ)^(-4*x) * ((↑(2*k) : ℝ)^(1/2 + 3*x - (1/2 - x))) *
      ((k : ℝ)^(1/2 - (x + 1/2)) * (k : ℝ)^(1 + 1/2 - (x - 1/2)))^2 =
    (k : ℝ)^4 := by
  have hk' : 0 < (k : ℝ) := by positivity
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) hk'.le,
    ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    show -4*x + (1/2 + 3*x - (1/2 - x)) = 0 by ring, Real.rpow_zero, one_mul,
    ← Real.rpow_add hk', sq, ← Real.rpow_add hk', ← Real.rpow_add hk',
    ← Real.rpow_natCast _ 4]
  congr 1
  push_cast
  ring

/-- The normalized weight on the positive real axis, away from half-integers. -/
theorem poch_limit (x : ℝ) (hx : 0 < x) (hne : ∀ m : ℕ, x ≠ (m : ℝ) + 1/2) :
    Tendsto (fun k : ℕ => (k : ℝ)^4 * B x * W x k) atTop
      (𝓝 (B x * (2 : ℝ)^(-4*x) * (Real.Gamma (1/2 + 3*x) / Real.Gamma (1/2 - x)) *
        ((Real.Gamma (1/2) * Real.Gamma (1 + 1/2)) /
          (Real.Gamma (x + 1/2) * Real.Gamma (x - 1/2)))^2)) := by
  have hp {a : ℝ} (ha : 0 < a) (m : ℕ) : a ≠ -m := by
    linarith [show 0 ≤ (m : ℝ) by positivity]
  have h₁ := poch_ratio_limit (1/2 - x) (1/2 + 3*x)
    (fun m e => hne m (by linarith)) (hp (by positivity))
  have h₂ := poch_ratio_limit (x + 1/2) (1/2) (hp (by positivity)) (hp (by positivity))
  have h₃ := poch_ratio_limit (x - 1/2) (1 + 1/2) (by
    intro m e
    cases m with
    | zero => exact hne 0 (by simp only [Nat.cast_zero] at *; linarith)
    | succ m => rw [Nat.cast_succ] at e; linarith [show 0 ≤ (m : ℝ) by positivity])
    (hp (by positivity))
  have hdouble : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ 2*k by omega) tendsto_id
  rw [← div_mul_div_comm]
  refine (((h₁.comp hdouble).const_mul (B x * (2 : ℝ)^(-4*x))).mul
    ((h₂.mul h₃).pow 2)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [← power_product x k hk, W]
  simp only [Function.comp_apply, div_eq_mul_inv, mul_inv]
  ring

end Sun524

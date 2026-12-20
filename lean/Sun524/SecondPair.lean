import Sun524.BilateralDefs
import Sun524.PochLimit
import Sun524.Shifts

/-! # The second WZ pair for nonnegative indices (Section 5) -/

namespace Sun524
open Filter Topology

private theorem b_succ (t : ℝ) (k : ℕ) :
    b t (k+1) = ((1/2+k)/(1+t+k))^4 * b t k := by
  unfold b
  rw [poch_succ, poch_succ, ← div_mul_div_comm, mul_pow, mul_comm]

private theorem b_shift (t : ℝ) (ht : 0 < t) (k : ℕ) :
    b (t+1) k = ((t+1)/(1+t+k))^4 * b t k := by
  unfold b
  rw [← add_assoc (1:ℝ) t 1, poch_up (1+t) k (by positivity), add_comm t 1]
  simp only [div_eq_mul_inv, mul_inv, inv_inv, mul_pow]
  ring1

/-- Equation (5.3) on the nonnegative half of the bilateral sum. -/
theorem WZ2 (t : ℝ) (ht : 0 < t) (k : ℕ) :
    V t k + q t * V (t+1) k = Z t k - Z t (k+1) := by
  unfold V q Z p
  rw [b_shift t ht, b_succ, Nat.cast_add, Nat.cast_one]
  field_simp
  ring1

/-- Euler's limit formula gives the exact coefficient of the power-law tail. -/
theorem b_limit (t : ℝ) (ht : 0 < t) :
    Tendsto (fun k : ℕ => (k:ℝ)^(2+4*t) * b t k) atTop
      (𝓝 ((Real.Gamma (1+t) / Real.Gamma (1/2))^4)) := by
  have hp {x : ℝ} (hx : 0 < x) (m : ℕ) : x ≠ -m := by
    linarith [show 0 ≤ (m:ℝ) by positivity]
  have h := poch_ratio_limit (1/2) (1+t) (hp (by positivity)) (hp (by positivity))
  refine (h.pow 4).congr' (Eventually.of_forall fun k => ?_)
  rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg k),
    show (1+t-1/2)*(↑(4:ℕ):ℝ) = 2+4*t by push_cast; ring]
  rfl

/-- The quadratic factor of `Z` leaves a decay of order `k ^ (-4*t)`. -/
theorem Z_tendsto (t : ℝ) (ht : 0 < t) :
    Tendsto (Z t) atTop (𝓝 0) := by
  have hpow : Tendsto (fun k : ℕ => (k:ℝ)^(-(4*t))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity : 0 < 4*t)).comp tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun k : ℕ => (k:ℝ)^2 * b t k) atTop (𝓝 0) := by
    have h := hpow.mul (b_limit t ht)
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [← mul_assoc, ← Real.rpow_add (show 0 < (k:ℝ) by positivity),
      show -(4*t)+(2+4*t) = (↑(2:ℕ):ℝ) by push_cast; ring, Real.rpow_natCast]
  have hi : Tendsto (fun k : ℕ => (k:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := (((hi.const_mul (24*t+4)).const_add 8).add ((hi.pow 2).const_mul (p t))).mul hb
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  unfold Z
  field_simp

end Sun524

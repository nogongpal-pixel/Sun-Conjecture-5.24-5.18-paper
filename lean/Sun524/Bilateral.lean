import Sun524.Guillera
import Sun524.MDefs
import Mathlib.Analysis.PSeries

/-! # Negative indices of the bilateral sum

The negative half is indexed by `k : ℕ`, representing the index `-(k+1)`.
The rising-factorial limit proves convergence for small positive shifts.
-/

noncomputable section
namespace Sun524
open Filter Asymptotics
open scoped Topology

/-- `V(t,-m)` with `m = k+1`. -/
def Vneg (t : ℝ) (k : ℕ) : ℝ :=
  8*t*(-4*((k:ℝ)+1)+2*t+1)*(poch (-t) (k+1) / poch (1/2) (k+1))^4

private theorem poch_cons (a : ℝ) (k : ℕ) : poch a (k+1) = a * poch (a+1) k := by
  rw [Nat.add_comm, poch_add]
  simp [poch]

/-- The coefficient of the leading power in the negative tail. -/
theorem mTerm_limit (t : ℝ) (ht' : t < 1/12) :
    Tendsto (fun k : ℕ => (k:ℝ)^(1+4*t) * mTerm t k)
      atTop (𝓝 (2*Real.pi^2 / Real.Gamma (1-t)^4)) := by
  have hp {x : ℝ} (hx : 0 < x) (n : ℕ) : x ≠ -n := by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hr := poch_ratio_limit (1-t) (1/2+1) (hp (by linarith)) (hp (by norm_num))
  have h := ((tendsto_natCast_atTop_atTop.const_div_atTop (3/2-t)).const_add 2).mul
    ((hr.const_mul 2).pow 4)
  rw [add_zero, Real.Gamma_add_one (by norm_num : (1/2:ℝ) ≠ 0), Real.Gamma_one_half_eq,
    ← mul_div_assoc, ← mul_assoc, show (2:ℝ)*(1/2) = 1 by norm_num, one_mul, div_pow,
    show (Real.sqrt Real.pi)^4 = Real.pi^2 by
      rw [show 4 = 2*2 by rfl, pow_mul, Real.sq_sqrt Real.pi_pos.le], ← mul_div_assoc] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [mTerm, poch_cons, mul_pow, mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg k),
    show (1/2+1-(1-t))*(↑(4:ℕ):ℝ) = 1+4*t+1 by push_cast; ring,
    Real.rpow_add (by positivity : (0:ℝ) < k), Real.rpow_one]
  field_simp
  ring

/-- The negative tail converges by comparison with the exponent `1+4*t` p-series. -/
theorem mTerm_summable (t : ℝ) (ht : 0 < t) (ht' : t < 1/12) : Summable (mTerm t) := by
  have hz : ∀ᶠ k : ℕ in atTop, (k:ℝ)^(1+4*t) ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with k hk using by positivity
  exact summable_of_isBigO_nat
    (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 1+4*t))
    ((isBigO_mul_iff_isBigO_div hz).mp (mTerm_limit t ht' |>.isBigO_one ℝ))

theorem Vneg_mTerm (t : ℝ) (k : ℕ) : Vneg t k = -16*t^5 * mTerm t k := by
  rw [Vneg, mTerm, poch_cons (-t), show -t+1 = 1-t by ring, mul_div_assoc]
  ring

theorem Vneg_summable (t : ℝ) (ht : 0 < t) (ht' : t < 1/12) : Summable (Vneg t) :=
  ((mTerm_summable t ht ht').mul_left (-16*t^5)).congr fun k => (Vneg_mTerm t k).symm

theorem Vneg_sum (t : ℝ) : (∑' k, Vneg t k) = -16*t^5 * mSum t := by
  simp only [Vneg_mTerm, tsum_mul_left, mSum]

/-- The special bilateral summation needed in the argument. -/
def BilateralEvaluation : Prop :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), A t * (Y t + ∑' k : ℕ, Vneg t k) =
    8/Real.pi^2 * Real.cos (Real.pi*t)

/-- Separate the two halves of the bilateral sum and use Guillera's transformation. -/
theorem bilateral_tail (h : BilateralEvaluation) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), U t =
      8/Real.pi^2 * Real.cos (Real.pi*t) + 16*t^5*A t*mSum t := by
  filter_upwards [h, self_mem_nhdsWithin] with t he ht
  rw [← guillera t ht, ← he, Vneg_sum]
  ring

end Sun524

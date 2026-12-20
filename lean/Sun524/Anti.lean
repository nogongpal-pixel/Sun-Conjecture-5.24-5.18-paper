import Sun524.ComplexBilateralDefs
import Sun524.Bilateral
import Sun524.Guillera
import Sun524.Upper
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex

/-! # Antiperiodicity on the common strip

The two real recurrences yield antiperiodicity on a short real interval.
Analytic continuation gives the complex identity on the overlap. At the
half-integer, the positive and negative summands cancel term by term.
-/

open Filter Set
open scoped Topology

namespace Sun524

variable (hr : ∀ t : ℝ, bilateral t = ((A t * (Y t + ∑' k : ℕ, Vneg t k) : ℝ) : ℂ))
    (hn : ∀ t : ℝ, 0 < t → t < 1/12 →
      (∑' k : ℕ, Vneg t k) + q t * (∑' k : ℕ, Vneg (t+1) k) = -p t)

include hr hn in
private theorem anti_real (t : ℝ) (ht : 0 < t) (ht' : t < 1/12) :
    bilateral ((t:ℂ)+1) = -bilateral t := by
  have hq : A (t+1) = q t * A t := A_shift t ht.le
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, hr, hr, ← Complex.ofReal_neg,
    Complex.ofReal_inj, hq]
  linear_combination A t * Y_recurrence t ht + A t * hn t ht ht'

theorem anti_extend
    (hd : ∀ z : ℂ, 0 < z.re → z.re < 3 → DifferentiableAt ℂ bilateral z)
    (hr : ∀ t : ℝ, bilateral t = ((A t * (Y t + ∑' k : ℕ, Vneg t k) : ℝ) : ℂ))
    (hn : ∀ t : ℝ, 0 < t → t < 1/12 →
      (∑' k : ℕ, Vneg t k) + q t * (∑' k : ℕ, Vneg (t+1) k) = -p t) :
    ∀ z : ℂ, 0 < z.re → z.re < 2 → bilateral (z+1) = -bilateral z := by
  let s := {z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re < 2}
  have hs : IsOpen s := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hsc : IsPreconnected s :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 2)).isPreconnected
  have h₁ : DifferentiableOn ℂ (fun z => bilateral (z+1)) s := by
    intro z hz
    obtain ⟨hz₁ : 0 < z.re, hz₂ : z.re < 2⟩ := hz
    exact ((hd (z+1) (by simp; linarith) (by simp; linarith)).comp z
      (differentiableAt_id.add_const 1)).differentiableWithinAt
  have h₂ : DifferentiableOn ℂ (fun z => -bilateral z) s := by
    intro z hz
    exact (hd z hz.1 (lt_trans hz.2 (by norm_num))).neg.differentiableWithinAt
  have h₁' : AnalyticOnNhd ℂ (fun z => bilateral (z+1)) s :=
    fun _ hz => h₁.analyticAt (hs.mem_nhds hz)
  have h₂' : AnalyticOnNhd ℂ (fun z => -bilateral z) s :=
    fun _ hz => h₂.analyticAt (hs.mem_nhds hz)
  let a : ℝ := 1/24
  have ha : (a : ℂ) ∈ s := by norm_num [s, a]
  have hlim : Tendsto Complex.ofReal (𝓝[>] a) (𝓝[≠] (a:ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Complex.continuous_ofReal.tendsto a).mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mem_compl_singleton_iff.mpr (fun he => (Set.mem_Ioi.mp ht).ne' (Complex.ofReal_inj.mp he))
  have he : ∃ᶠ z in 𝓝[≠] (a:ℂ), bilateral (z+1) = -bilateral z := by
    refine hlim.frequently (Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsGT (by norm_num [a] : a < 1/12)] with t ht
    exact anti_real hr hn t (lt_trans (by norm_num [a] : 0 < a) ht.1) ht.2
  exact fun z h h' => h₁'.eqOn_of_preconnected_of_frequently_eq h₂' hsc ha he ⟨h, h'⟩

private theorem pair_half (k : ℕ) : Vneg (1/2) k = -V (1/2) k := by
  have hp (a : ℝ) : poch a (k+1) = a * poch (a+1) k := by
    rw [Nat.add_comm, poch_add]
    simp [poch]
  rw [Vneg, V, b, hp, hp (1/2), show -(1/2:ℝ)+1 = 1/2 by norm_num, add_comm (1/2:ℝ) 1]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

include hr in
theorem bilateral_half : bilateral (1/2) = 0 := by
  rw [show (1/2:ℂ) = ((1/2:ℝ) : ℂ) by simp, hr, Y]
  simp only [pair_half, tsum_neg, add_neg_cancel, mul_zero, Complex.ofReal_zero]

end Sun524

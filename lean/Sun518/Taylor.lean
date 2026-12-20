import Sun518.Defs
import Mathlib.Analysis.Calculus.Taylor

/-! # Recovering the derivatives from a right-hand expansion

The expansion is only assumed for positive shifts. Taylor's theorem applies in a
neighborhood of zero, and polynomial coefficients are unique even after restricting
the remainder estimate to the right.
-/

open Asymptotics Filter
open scoped Topology

namespace Sun518

/-- The constant term vanishes by continuity. Dividing by `t > 0` then gives
the same estimate for the remaining coefficients, with the order lowered by one. -/
private theorem coeff_zero_of_isLittleO {c : ℕ → ℝ} {n : ℕ}
    (h : (fun t : ℝ => ∑ i ∈ Finset.range (n + 1), c i * t ^ i) =o[𝓝[>] 0]
      (fun t => t ^ n)) (i : ℕ) (hi : i ≤ n) : c i = 0 := by
  have hc : Continuous (fun t : ℝ => ∑ k ∈ Finset.range (n + 1), c k * t ^ k) := by
    fun_prop
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h0 : c 0 = 0 := by
    have hlim := tendsto_nhds_unique ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
      (h.tendsto_zero_of_tendsto (ht.pow n))
    simpa [Finset.sum_range_succ', pow_succ] using hlim
  cases i with
  | zero => exact h0
  | succ i =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero i hi)
    | succ n =>
      refine coeff_zero_of_isLittleO (c := fun k => c (k + 1)) (n := n) ?_ i
        (Nat.le_of_succ_le_succ hi)
      refine IsLittleO.of_bound fun ε hε => ?_
      filter_upwards [h.bound hε, self_mem_nhdsWithin] with t hb ht'
      have hpos : 0 < ‖t‖ := norm_pos_iff.mpr (Set.mem_Ioi.mp ht').ne'
      rw [Finset.sum_range_succ', h0, zero_mul, add_zero] at hb
      simp only [pow_succ, ← mul_assoc, ← Finset.sum_mul, norm_mul,
        mul_le_mul_iff_left₀ hpos] at hb
      exact hb
termination_by i

/-- Identify each derivative from a finite expansion along positive real shifts. -/
theorem iteratedDeriv_of_right_expansion {f : ℝ → ℝ} {n : ℕ} {c : ℕ → ℝ}
    (hf : ContDiffAt ℝ n f 0)
    (he : (fun t => f t - ∑ i ∈ Finset.range (n + 1), c i * t ^ i) =o[𝓝[>] 0]
      (fun t => t ^ n)) (i : ℕ) (hi : i ≤ n) :
    iteratedDeriv i f 0 = (i.factorial : ℝ) * c i := by
  obtain ⟨s, hs, hs'⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp hs
  have h0 : (0 : ℝ) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  have ht := taylor_isLittleO (n := n) (convex_ball (0 : ℝ) r) h0 (hs'.mono hr')
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds _ hr)] at ht
  simp only [sub_zero] at ht
  have hd : (fun t : ℝ => ∑ k ∈ Finset.range (n + 1),
      ((k.factorial : ℝ)⁻¹ * iteratedDeriv k f 0 - c k) * t ^ k) =o[𝓝[>] 0]
        (fun t => t ^ n) := by
    refine (he.sub (ht.mono nhdsWithin_le_nhds)).congr_left fun t => ?_
    rw [sub_sub_sub_cancel_left, taylor_within_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball h0, sub_zero, smul_eq_mul]
    ring
  have hc := sub_eq_zero.mp (coeff_zero_of_isLittleO hd i hi)
  exact (inv_mul_eq_iff_eq_mul₀ (by positivity : (i.factorial : ℝ) ≠ 0)).mp hc

theorem derivatives (hs : ContDiffAt ℝ 5 S 0) (he : Expansion) :
    iteratedDeriv 1 S 0 = 0 ∧ iteratedDeriv 2 S 0 = -250 ∧ iteratedDeriv 3 S 0 = 0 ∧
    iteratedDeriv 4 S 0 = 15000 * Real.pi ^ 2 ∧ iteratedDeriv 5 S 0 = -6510000 * zeta3 := by
  let c : ℕ → ℝ
    | 0 => 375 / (4 * Real.pi ^ 2)
    | 2 => -125
    | 4 => 625 * Real.pi ^ 2
    | 5 => -54250 * zeta3
    | _ => 0
  have ho : (fun t : ℝ => S t - ∑ i ∈ Finset.range (5 + 1), c i * t ^ i) =o[𝓝[>] 0]
      (fun t => t ^ 5) := by
    unfold Expansion at he
    refine (he.trans_isLittleO ((isLittleO_pow_pow (by decide : 5 < 6)).mono
      nhdsWithin_le_nhds)).congr_left fun t => ?_
    norm_num [Finset.sum_range_succ, c, mainPoly]
    ring
  have h := iteratedDeriv_of_right_expansion (n := 5) hs ho
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [h _ (by decide)]
    norm_num [Nat.factorial, c] <;> ring

end Sun518

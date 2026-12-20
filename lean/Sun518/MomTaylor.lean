import Sun518.CoeffSmooth
import Mathlib.Analysis.Calculus.Taylor

/-! # Taylor expansion of the three moments at the common point -/

noncomputable section
open Asymptotics Filter Topology
namespace Sun518

theorem mom_taylor (i : ℕ) :
    (fun t => mom t i - (vec 0 i + t*vec 1 i + t^2*vec 2 i)) =O[𝓝[>] (0:ℝ)]
      (fun t => t^3) := by
  obtain ⟨s, hs, hs'⟩ := (mom_smooth i).contDiffOn (m := 3) (by norm_num) (by simp)
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp hs
  have h0 : (0 : ℝ) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  have ht := taylor_isLittleO (n := 3) (convex_ball (0 : ℝ) r) h0 (hs'.mono hr')
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds _ hr)] at ht
  simp only [sub_zero] at ht
  have hc := (isBigO_refl (fun t : ℝ => t^3) (𝓝[>] 0)).const_mul_left (vec 3 i)
  refine ((ht.mono nhdsWithin_le_nhds).isBigO.add hc).congr_left fun t => ?_
  rw [taylor_within_apply]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    iteratedDerivWithin_of_isOpen Metric.isOpen_ball h0, smul_eq_mul, sub_zero, vec]
  ring

end Sun518

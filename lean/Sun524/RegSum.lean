import Sun524.FinitePart
import Sun524.RegKernel
import Sun524.RegIdentity

/-! # Regularity of the finite part -/

open Asymptotics Filter Set
open scoped Topology

namespace Sun524

theorem regTerm_summable_near {t : ℝ} (ht : t ∈ Ioo (-(1/16)) (1/16)) :
    Summable (regTerm t) :=
  ((regKernel_summable ht).mul_left (2*Real.pi^2 / Real.Gamma (1-t)^4)).congr
    fun k => (regTerm_eq k ht.2).symm

theorem regSum_diff : DifferentiableAt ℝ regSum 0 := by
  have h : DifferentiableAt ℝ (fun t => Real.Gamma (1-t)) 0 := by
    apply DifferentiableAt.comp (g := Real.Gamma) (f := fun t => 1-t)
    · exact (smooth_gamma (by norm_num)).differentiableAt (by norm_num)
    · fun_prop
  have hc : DifferentiableAt ℝ (fun t => 2*Real.pi^2 / Real.Gamma (1-t)^4) 0 :=
    (differentiableAt_const _).div (h.pow 4) (by simp)
  refine (hc.fun_mul regKernel_sum_diff).congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ) < 1/16)] with t ht
  rw [regSum, ← tsum_mul_left]
  exact tsum_congr fun k => regTerm_eq k ht

/-- Only the constant evaluation remains after regularization. -/
theorem finite_part_of_value
    (hv : regSum 0 = 6*Real.pi^2*Real.log 2 - 28*zeta3) :
    (fun t => A t * mSum t - (Real.pi^2/(2*t) - 28*zeta3)) =O[𝓝[>] (0 : ℝ)] (fun t => t) := by
  refine finite_part ?_ regSum_diff hv
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : -(1/16 : ℝ) < 0)
    (by norm_num : (0:ℝ) < 1/16))] with t ht using regTerm_summable_near ht

end Sun524

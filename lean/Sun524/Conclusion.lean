import Sun524.InitialDeriv
import Sun524.JDisc
import Sun524.Correction
import Sun524.Combine
import Sun524.Transformation
import Sun524.Bilateral
import Sun524.RegSum
import Sun524.Legendre

/-! # The fifth-order correction and the two routes to the derivative sums -/

open Filter Topology Asymptotics
namespace Sun524

theorem J_expansion : JExpansion :=
  have hd := (J_smooth.differentiableAt (by norm_num)).hasDerivAt
  linear_expansion J_smooth J_zero (by rwa [J_prime J_diff_sum] at hd)

/-- The correction from the initial row, including its exact fifth coefficient. -/
theorem initial_correction :
    (fun t => E t - 84*zeta3*t^5) =O[𝓝[>] (0:ℝ)] (fun t => t^6) :=
  correction B_expansion C_expansion J_expansion

theorem expansion_of_companion (hr : RowLimit) (hu : CompanionExpansion) : Expansion :=
  combine E (transformation hr) initial_correction hu

/-- Derivation of the comparison expansion by bilateral completion and
evaluation of the finite part. -/
theorem companion (he : BilateralEvaluation) (hl : LegendreIdentity) : CompanionExpansion :=
  have hf := finite_part_of_value (reg_value hl)
  have ho := (hf.const_mul_left 16).mul (isBigO_refl (fun t : ℝ => t^5) (𝓝[>] 0))
  ho.congr' (((bilateral_tail he).and self_mem_nhdsWithin).mono fun t ht =>
    have ht0 : 0 < t := ht.2
    by
      simp only [ht.1]
      field_simp
      ring) (Eventually.of_forall fun t => by ring)


theorem of_three_inputs (hr : RowLimit) (he : BilateralEvaluation)
    (hl : LegendreIdentity) : Conjecture524 :=
  of_expansion (expansion_of_companion hr (companion he hl))

end Sun524

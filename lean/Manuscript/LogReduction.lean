import Manuscript.LogBoundary
import Manuscript.LogDelta
import Manuscript.LogCorrection
import Sun518.Combine
import Sun518.Beta

/-! # Final reduction in Section 7

Add the three sixth-order errors before multiplying by the bounded
Gamma quotient. Joining the forward intervals and subtracting the return
integral gives the Mellin contribution.
-/

noncomputable section
open Real Filter Topology Asymptotics
namespace Sun518.MS

private theorem J_bound : (fun t => J t^2) =O[𝓝[>] (0:ℝ)] (fun _ => (1:ℝ)) := by
  have h : DifferentiableAt ℝ J 0 := by
    unfold J
    fun_prop (disch := first | positivity | (intro n; simp; linarith [Nat.cast_nonneg (α := ℝ) n]))
  exact ((h.continuousAt.tendsto.pow 2).mono_left nhdsWithin_le_nhds).isBigO_one ℝ

private theorem mellin_contribution {t : ℝ} (ht : 0 < t)
    (hmellin : I delta t = 1/(2*π^2*t^3*a t)) :
    J t^2 * (t^3 * ((1 - 8*π^2*t^2) * 1728^(-t) * I delta t)) =
      J t/(2*π^2) * (1-8*π^2*t^2) := by
  have ha := a_pos t ht.le
  rw [hmellin, J_eq, rpow_neg (by norm_num : (0:ℝ) ≤ 1728)]
  field_simp [pi_ne_zero]

theorem reduction_of_split
    (hsplit : (fun t => S t / (375 * J t^2) - (edge t t/2 +
      t^3 * ((∫ q in u..1, density t q * X t q) + (∫ q in (1:ℝ)..0, density t q * Y t q) +
      (∫ q in (1:ℝ)..0, density t q * correction t q))))
        =O[𝓝[>] (0:ℝ)] (fun t => t^6))
    (hv : ∀ t : ℝ, 0 < t → edge t t / 2 =
      abg t u 0 ^ 2/(4*π^2) - abg t u 1 ^ 2 + 4*π^2*abg t u 2 ^ 2)
    (hmellin : ∀ t : ℝ, 0 < t → I delta t = 1/(2*π^2*t^3*a t)) : Reduction := by
  have h := (hsplit.add (boundary_expansion hv)).add correction_expansion
  unfold Reduction
  refine (J_bound.mul h).congr' ?_ (Eventually.of_forall fun _ => one_mul _)
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have hx := X_integrable zero_lt_one le_rfl ht
  have hx₁ := X_integrable (show 0 < u by norm_num [u]) (by norm_num [u]) ht
  have hx₂ := hx₁.symm.trans hx
  rw [← mellin_contribution ht (hmellin t ht), ← XY_integral ht,
    ← intervalIntegral.integral_add_adjacent_intervals hx₁ hx₂]
  field_simp [(J_pos t ht.le).ne', pi_ne_zero]
  ring

end Sun518.MS

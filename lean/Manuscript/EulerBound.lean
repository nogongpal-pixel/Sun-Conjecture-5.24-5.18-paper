import Manuscript.EulerUniform
import Manuscript.Shift

/-! # Restriction and bounds for complex Euler derivatives -/
noncomputable section
open Complex Filter Topology Set
namespace Sun518.MS

private theorem deriv_cast (f : ℝ → ℝ) (q : ℝ) :
    deriv (fun x => (f x : ℂ)) q = ((deriv f q : ℝ) : ℂ) := by
  by_cases h : DifferentiableAt ℝ f q
  · exact h.hasDerivAt.ofReal_comp.deriv
  have hn : ¬DifferentiableAt ℝ (fun x => (f x : ℂ)) q := by
    intro hn
    exact h (reCLM.differentiableAt.comp q hn)
  rw [deriv_zero_of_not_differentiableAt h, deriv_zero_of_not_differentiableAt hn, ofReal_zero]

theorem euler_cast (k : ℕ) (t q : ℝ) (ht : 0 < t) (ht' : t < 1/8)
    (hq : 0 < q) (hq' : q < 1) :
    thetaC^[k] (Fc t) q = (jet (F t) q k : ℂ) := by
  induction k generalizing q with
  | zero => exact Fc_real t q ht ht' hq hq'
  | succ k ih =>
    have he : thetaC^[k] (Fc t) =ᶠ[𝓝 q] (fun x => (theta^[k] (F t) x : ℂ)) := by
      filter_upwards [lt_mem_nhds hq, gt_mem_nhds hq'] with x hx hx' using ih x hx hx'
    rw [Function.iterate_succ_apply', thetaC, he.deriv_eq, deriv_cast, jet,
      Function.iterate_succ_apply', theta, ofReal_mul]

theorem euler_ext (k : ℕ) (t q : ℝ) (ht : 0 < t) (ht' : t < 1/8)
    (hq : 0 < q) (hq' : q < 1) :
    (thetaC^[k] (Fc t) q).re = jet (F t) q k := by
  rw [euler_cast k t q ht ht' hq hq', ofReal_re]

theorem euler_bound (k : ℕ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ q ∈ Set.Icc a b, ∀ z : ℂ, ‖z‖ < 1/8 →
      ‖thetaC^[k] (Fc z) q‖ ≤ K := by
  have hs : IsCompact {x : ℂ × ℝ | ‖x.1‖ ≤ 1/8 ∧ x.2 ∈ Set.Icc a b} := by
    convert (isCompact_closedBall (0:ℂ) (1/8)).prod (isCompact_Icc (a := a) (b := b)) using 1
    ext x
    simp
  have hc := (Fc_euler_uniform k a b ha hab hb).continuousOn
  suffices hf : ∀ N : ℕ, ContinuousOn
      (fun x : ℂ × ℝ => ∑ n ∈ Finset.range N, FcTerm k n x.1 x.2)
      {x | ‖x.1‖ ≤ 1/8 ∧ x.2 ∈ Icc a b} by
    obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn (hc (Eventually.of_forall hf))
    exact ⟨max 1 C, lt_max_of_lt_left zero_lt_one,
      fun q hq z hz => (hC (z,q) ⟨hz.le, hq⟩).trans (le_max_right _ _)⟩
  intro N
  refine continuousOn_finset_sum _ (fun n _ x hx => ContinuousAt.continuousWithinAt ?_)
  have h₁ := (bShift_analytic x.1 (hx.1.trans_lt (by norm_num)) n).continuousAt
  have h₂ : x.2 ≠ 0 := (ha.trans_le hx.2.1).ne'
  unfold FcTerm
  fun_prop (disch := assumption)

end Sun518.MS

import Sun524.WZDefs
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Combining the transformation and the two asymptotic expansions -/

open Asymptotics Filter
open scoped Topology

namespace Sun524

/-- The required expansion of the alternating companion series. -/
def CompanionExpansion : Prop :=
  (fun t => U t - (8/Real.pi^2 * Real.cos (Real.pi*t) + 8*Real.pi^2*t^4 - 448*zeta3*t^5))
    =O[𝓝[>] (0 : ℝ)] (fun t => t^6)

private theorem cos_taylor_bound (a : ℝ) (n : ℕ) :
    (fun t => Real.cos (a*t) - taylorWithinEval Real.cos n Set.univ 0 (a*t))
      =O[𝓝[>] (0 : ℝ)] (fun t => t^n) := by
  have h := taylor_isLittleO (n := n) convex_univ (Set.mem_univ (0 : ℝ))
    Real.contDiff_cos.contDiffOn
  simp only [nhdsWithin_univ, sub_zero] at h
  have ha : Tendsto (fun t : ℝ => a*t) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_const.mul continuous_id' : Continuous (fun t : ℝ => a*t)).tendsto 0
      |>.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  refine (h.isBigO.comp_tendsto ha).trans ?_
  exact (isBigO_const_mul_self (a^n) (fun t : ℝ => t^n) _).congr_left
    fun t => (mul_pow a t n).symm

theorem cos_expansion (a : ℝ) :
    (fun t => Real.cos (a*t) - (1 - (a*t)^2/2 + (a*t)^4/24))
      =O[𝓝[>] (0 : ℝ)] (fun t => t^6) := by
  refine ((cos_taylor_bound a 6).add (isBigO_const_mul_self (-(a^6)/720) _ _)).congr_left
    fun t => ?_
  norm_num [taylor_within_apply, iteratedDerivWithin_univ, Finset.sum_range_succ, Nat.factorial]
  ring

private theorem cos_sub_one (a : ℝ) :
    (fun t => Real.cos (a*t) - 1) =O[𝓝[>] (0 : ℝ)] (fun t => t^2) := by
  refine ((cos_taylor_bound a 2).add (isBigO_const_mul_self (-(a^2)/2) _ _)).congr_left
    fun t => ?_
  norm_num [taylor_within_apply, iteratedDerivWithin_univ, Finset.sum_range_succ, Nat.factorial]
  ring

private theorem continuous_mul_error {f g : ℝ → ℝ} {n : ℕ} (hf : ContinuousAt f 0)
    (hg : g =O[𝓝[>] (0 : ℝ)] (fun t => t^n)) :
    (fun t => f t * g t) =O[𝓝[>] (0 : ℝ)] (fun t => t^n) := by
  simpa only [one_mul] using
    ((hf.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ).mul hg

/-- Double the angle in the squared cosine, and use `cos (πt) - 1 = O(t²)`
for the terms of orders four and five. -/
theorem combine (E : ℝ → ℝ)
    (ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), S t = 6/Real.pi^2 + 3/4*Real.cos (Real.pi*t)*U t + E t)
    (he : (fun t => E t - 84*zeta3*t^5) =O[𝓝[>] (0 : ℝ)] (fun t => t^6))
    (hu : CompanionExpansion) : Expansion := by
  unfold CompanionExpansion at hu
  have hU := continuous_mul_error
    (f := fun t => 3/4*Real.cos (Real.pi*t)) (by fun_prop) hu
  have hsq := (cos_expansion (2*Real.pi)).const_mul_left (3/Real.pi^2)
  have h45 := continuous_mul_error
    (f := fun t => 6*Real.pi^2 - 336*zeta3*t) (by fun_prop)
    (((cos_sub_one Real.pi).mul (isBigO_refl (fun t : ℝ => t^4) _)).congr_right
      (g₂ := fun t => t^6) (fun t => (pow_add t 2 4).symm))
  refine (((hU.add he).add hsq).add h45).congr' ?_ .rfl
  filter_upwards [ht] with t ht'
  rw [ht', mul_assoc (2 : ℝ) Real.pi t, Real.cos_two_mul]
  unfold mainPoly
  field_simp [Real.pi_ne_zero]
  ring

end Sun524

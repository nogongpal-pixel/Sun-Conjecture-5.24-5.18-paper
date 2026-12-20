import Sun518.Analytic
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # Extension of the remainder estimate to complex shifts

For a holomorphic function, a bound along the positive real axis detects
the order of vanishing at zero. This identifies the full complex expansion
from the real estimates in the transformation.
-/

noncomputable section

namespace Sun518

open Asymptotics Filter
open scoped Topology

def complexPoly (t : ℂ) : ℂ :=
  375/(4*(Real.pi : ℂ)^2) - 125*t^2 + 625*(Real.pi : ℂ)^2*t^4 - 54250*(zeta3 : ℂ)*t^5

def ComplexExpansion : Prop :=
  (fun z => Sc z - complexPoly z) =O[𝓝 (0 : ℂ)] (fun z => z^6)

/-- A nonzero leading coefficient of order less than `n` would contradict
the given bound after dividing by its power on positive real shifts. -/
private theorem analytic_bound_of_right_bound {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (n : ℕ) (h : (fun t : ℝ => f t) =O[𝓝[>] 0] (fun t => (t : ℂ)^n)) :
    f =O[𝓝 0] (fun z => z^n) := by
  by_cases hz : ∀ᶠ z in 𝓝 0, f z = 0
  · apply IsBigO.of_bound'
    filter_upwards [hz] with z h₀
    rw [h₀, norm_zero]
    exact norm_nonneg _
  obtain ⟨k, g, hg, hg₀, he⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hz
  simp only [sub_zero, smul_eq_mul] at he
  have hk : n ≤ k := by
    by_contra! hkn
    have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have ho := h.trans_isLittleO ((isLittleO_pow_pow hkn).comp_tendsto ht)
    have hzero : Tendsto (fun t : ℝ => g t) (𝓝[>] 0) (𝓝 0) := by
      refine ho.tendsto_div_nhds_zero.congr' ?_
      filter_upwards [ht.eventually he, self_mem_nhdsWithin] with t he' ht'
      have hpos := Set.mem_Ioi.mp ht'
      simp only [Function.comp_apply, he']
      exact mul_div_cancel_left₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hpos.ne'))
    exact hg₀ (tendsto_nhds_unique (hg.continuousAt.tendsto.comp ht) hzero)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hc : ContinuousAt (fun z : ℂ => z^d * g z) 0 :=
    (continuousAt_id.pow d).mul hg.continuousAt
  refine ((isBigO_refl (fun z : ℂ => z^n) (𝓝 0)).mul
    (hc.tendsto.isBigO_one ℂ)).congr' ?_ (Eventually.of_forall fun _ => mul_one _)
  filter_upwards [he] with z hz'
  rw [hz', pow_add, mul_assoc]

theorem Sc_real (t : ℝ) : Sc t = (S t : ℂ) := by
  simp only [Sc, S, Complex.ofReal_tsum, ← Complex.ofReal_natCast, ← Complex.ofReal_add, gc_real]

private theorem complexPoly_real (t : ℝ) : complexPoly t = (mainPoly t : ℂ) := by
  unfold complexPoly mainPoly
  push_cast
  rfl

/-- The full order-six remainder bound in a complex neighborhood of zero. -/
theorem complex_expansion (h : Expansion) : ComplexExpansion := by
  have hp : AnalyticAt ℂ complexPoly 0 := by
    apply Differentiable.analyticAt
    unfold complexPoly
    fun_prop
  refine analytic_bound_of_right_bound (f := fun z => Sc z - complexPoly z)
    (analytic_Sc.sub hp) 6 ?_
  unfold Expansion at h
  obtain ⟨c, hc⟩ := isBigO_iff.mp h
  refine IsBigO.of_bound c ?_
  filter_upwards [hc] with t ht
  simpa only [Sc_real, complexPoly_real, ← Complex.ofReal_sub, ← Complex.ofReal_pow,
    Complex.norm_real] using ht

end Sun518

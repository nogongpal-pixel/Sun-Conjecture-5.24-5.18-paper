import Sun524.Strip
import Sun524.Growth
import Sun524.BilateralZero
import Sun524.Extension
import Sun524.Anti
import Sun524.NegativeShift
import Sun524.Uniqueness

/-! # Completing the bilateral evaluation
The value at zero comes from a one-sided limit. The power series and gamma
quotients in the open strip need not themselves be defined by those formulas at zero.
-/
open Filter Topology
namespace Sun524

theorem entire_extension :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ z : ℂ, f (z+1) = -f z) ∧
      (∀ z : ℂ, 0 < z.re → z.re < 3 → f z = bilateral z) :=
  extend_anti bilateral bilateral_diff
    (anti_extend bilateral_diff bilateral_real negative_shift)

private theorem extension_at_zero {f : ℂ → ℂ} (hd : Differentiable ℂ f)
    (he : ∀ z : ℂ, 0 < z.re → z.re < 3 → f z = bilateral z) :
    f 0 = ((8/Real.pi^2 : ℝ) : ℂ) :=
  have ht : Tendsto (fun t : ℝ => f t) (𝓝[>] 0) (𝓝 (f 0)) :=
    by simpa only [Complex.ofReal_zero] using
      (hd.continuous.comp Complex.continuous_ofReal).continuousAt.continuousWithinAt
        (x := (0:ℝ)) (s := Set.Ioi 0)
  have hu := Complex.continuous_ofReal.continuousAt.tendsto.comp bilateral_zero
  have hi : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioo 0 3 :=
    eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num))
  tendsto_nhds_unique ht (hu.congr' (hi.mono fun t h =>
    ((he t h.1 h.2).trans (bilateral_real t)).symm))


/-- The evaluation is required only on a real right neighborhood of the origin. -/
theorem bilateral_evaluation : BilateralEvaluation :=
  let ⟨f,hd,hp,he⟩ := entire_extension
  have hh : f (1/2) = 0 :=
    (he _ (by norm_num) (by norm_num)).trans (bilateral_half bilateral_real)
  let ⟨c,n,hg⟩ := bilateral_growth
  have hb : ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 →
      ‖f z‖ ≤ c * (1+|z.im|)^n * Real.exp (2*Real.pi*|z.im|) :=
    fun z hz hz' => by simpa only [he z (by linarith) (by linarith)] using hg z hz hz'
  have hc := cos_unique f hd hp hh ⟨c,n,hb⟩
  have hi : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioo 0 3 :=
    eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num))
  hi.mono fun t ht => Complex.ofReal_injective <|
    calc
      _ = bilateral t := (bilateral_real t).symm
      _ = f t := (he t ht.1 ht.2).symm
      _ = _ := by simp only [hc t, extension_at_zero hd he, Complex.ofReal_mul, Complex.ofReal_cos]

end Sun524

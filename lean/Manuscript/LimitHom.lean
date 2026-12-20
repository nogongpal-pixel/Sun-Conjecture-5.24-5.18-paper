import Manuscript.Defs
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! # Passing to the limit in the Euler differential equation

Uniform convergence of the Euler jets on compact subintervals gives
uniform convergence of their derivatives away from the origin. -/

noncomputable section
open Filter Topology Set
namespace Sun518.MS

private theorem uniform_div {a b : ℝ} (ha : 0 < a)
    {F : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hu : TendstoUniformlyOn F g (𝓝[>] (0:ℝ)) (Icc a b)) :
    TendstoUniformlyOn (fun t q => F t q / q) (fun q => g q / q)
      (𝓝[>] (0:ℝ)) (Ioo a b) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu (ε*a) (mul_pos hε ha)] with t ht q hq
  have hq' := ha.trans hq.1
  rw [dist_eq_norm, ← sub_div, norm_div, Real.norm_of_nonneg hq'.le,
    div_lt_iff₀ hq', ← dist_eq_norm]
  exact (ht q (Ioo_subset_Icc_self hq)).trans (mul_lt_mul_of_pos_left hq.1 hε)

private theorem jet_derivative {f : ℝ → ℝ} {q : ℝ} (hq : 0 < q) (hf : Regular f q)
    (i : ℕ) (hi : i ≤ 2) :
    HasDerivAt (fun z => jet f z i) (jet f q (i+1) / q) q := by
  refine (hf i hi).hasDerivAt.congr_deriv ?_
  simp only [jet, Function.iterate_succ_apply', theta, mul_div_cancel_left₀ _ hq.ne']

/-- The limit of the jets is a jet, and the limiting source is zero. -/
theorem limit_hom (f : ℝ → ℝ → ℝ) (g : ℕ → ℝ → ℝ)
    (hr : ∀ t : ℝ, 0 < t → ∀ q ∈ Ioo (0:ℝ) 1, Regular (f t) q)
    (hu : ∀ i : ℕ, i ≤ 3 → ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      TendstoUniformlyOn (fun t q => jet (f t) q i) (g i) (𝓝[>] (0:ℝ)) (Icc a b))
    (ho : ∀ q ∈ Ioo (0:ℝ) 1, Tendsto (fun t => op q (jet (f t) q)) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    ∀ q ∈ Ioo (0:ℝ) 1, Hom (g 0) q ∧ ∀ i : ℕ, i ≤ 3 → jet (g 0) q i = g i q := by
  have hd (i : ℕ) (hi : i ≤ 2) (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (g i) (g (i+1) q / q) q := by
    obtain ⟨a,ha,haq⟩ := exists_between hq.1
    obtain ⟨b,hqb,hb⟩ := exists_between hq.2
    have h₀ := hu i (by omega) a b ha (haq.trans hqb) hb
    have h₁ := hu (i+1) (by omega) a b ha (haq.trans hqb) hb
    refine hasDerivAt_of_tendstoUniformlyOn (f := fun t z => jet (f t) z i)
      (g' := fun z => g (i+1) z / z) isOpen_Ioo
      (uniform_div ha h₁) ?_ (fun _ hz => h₀.tendsto_at (Ioo_subset_Icc_self hz)) ⟨haq,hqb⟩
    filter_upwards [self_mem_nhdsWithin] with t ht z hz
    exact jet_derivative (ha.trans hz.1) (hr t ht z ⟨ha.trans hz.1,hz.2.trans hb⟩) i hi
  have he (i : ℕ) (hi : i ≤ 3) (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 1) : jet (g 0) q i = g i q := by
    induction i generalizing q
    · rfl
    rename_i i ih
    have hv : theta^[i] (g 0) =ᶠ[𝓝 q] g i :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hq) fun z hz => ih (by omega) z hz
    rw [jet, Function.iterate_succ_apply', theta, hv.deriv_eq, (hd i (by omega) q hq).deriv,
      mul_div_cancel₀ _ hq.1.ne']
  intro q hq
  refine ⟨⟨?_, ?_⟩, fun i hi => he i hi q hq⟩
  · intro i hi
    exact (hd i hi q hq).differentiableAt.congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioo.mem_nhds hq) fun z hz => he i (by omega) z hz)
  obtain ⟨a,ha,haq⟩ := exists_between hq.1
  obtain ⟨b,hqb,hb⟩ := exists_between hq.2
  have ht (i : ℕ) (hi : i ≤ 3 := by decide) :=
    (hu i hi a b ha (haq.trans hqb) hb).tendsto_at (show q ∈ Icc a b from ⟨haq.le,hqb.le⟩)
  rw [op, he 3 le_rfl q hq, he 2 (by decide) q hq, he 1 (by decide) q hq, he 0 (by decide) q hq]
  exact tendsto_nhds_unique (((ht 3).const_mul (1-q)).sub
    (((((ht 2).const_mul (3/2)).add ((ht 1).const_mul (23/36))).add
      ((ht 0).const_mul (5/72))).const_mul q)) (ho q hq)

end Sun518.MS

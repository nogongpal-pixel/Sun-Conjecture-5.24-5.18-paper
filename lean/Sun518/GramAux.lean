import Sun518.FiniteMom

/-! # Four Gram entries from ray limits

Taking first and second differences of the pairing needs only its quadratic
asymptotic along five rays. These four entries suffice for the determinant.
-/

noncomputable section
open Asymptotics Filter Topology
namespace Sun518

private theorem selfForm_limit {f g : ℝ → ℕ → ℝ} {x y : ℕ → ℝ}
    (hf : ∀ i, Tendsto (fun t => f t i) (𝓝[>] 0) (𝓝 (x i)))
    (hg : ∀ i, Tendsto (fun t => g t i) (𝓝[>] 0) (𝓝 (y i))) :
    Tendsto (fun t => selfForm (f t) (g t)) (𝓝[>] 0) (𝓝 (selfForm x y)) := by
  have h₂ := ((((hf 2).mul (hg 0)).sub ((hf 1).mul (hg 1))).add
    ((hf 0).mul (hg 2))).const_mul (1-u)
  have h₁ := (((hf 1).mul (hg 0)).add ((hf 0).mul (hg 1))).const_mul (u/2)
  exact (h₂.sub h₁).sub (((hf 0).const_mul (5*u/36)).mul (hg 0))

set_option maxHeartbeats 500000 in
theorem gram_of_expansion
    (hv : ∀ i : ℕ, (fun t => mom t i - (vec 0 i + t*vec 1 i + t^2*vec 2 i))
      =O[𝓝[>] (0:ℝ)] (fun t => t^3))
    (he : ∀ a b : ℝ, 0 < a → 0 < b → Tendsto
      (fun x : ℝ => selfForm (mom (a*x)) (mom (b*x)) / x^2) (𝓝[>] 0) (𝓝 (a^2-a*b+b^2))) :
    selfForm (vec 0) (vec 0) = 0 ∧ selfForm (vec 0) (vec 1) = 0 ∧
    selfForm (vec 0) (vec 2) = 1 ∧ selfForm (vec 1) (vec 1) = -1 := by
  have h₀ (i : ℕ) := (finite_mom_tendsto hv i).1
  have h₁ (i : ℕ) := (finite_mom_tendsto hv i).2.1
  have h₂ (i : ℕ) := (finite_mom_tendsto hv i).2.2
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h11 := he 1 1 (by norm_num) (by norm_num)
  have h12 := he 1 2 (by norm_num) (by norm_num)
  have h13 := he 1 3 (by norm_num) (by norm_num)
  have h21 := he 2 1 (by norm_num) (by norm_num)
  have h22 := he 2 2 (by norm_num) (by norm_num)
  norm_num at h11 h12 h13 h21 h22
  refine ⟨tendsto_nhds_unique (selfForm_limit h₀ h₀) ?_,
    tendsto_nhds_unique (selfForm_limit h₀ h₁) ?_,
    tendsto_nhds_unique (selfForm_limit h₀ h₂) ?_,
    tendsto_nhds_unique (selfForm_limit h₁ h₁) ?_⟩
  · have h := h11.mul (hx.pow 2)
    norm_num at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hp : 0 < t := ht
    field_simp
  · have h := (h12.sub h11).mul hx
    norm_num at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hp : 0 < t := ht
    simp only [selfForm]
    field_simp
    ring
  · have h := ((h13.sub (h12.const_mul 2)).add h11).div_const 2
    norm_num at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hp : 0 < t := ht
    simp only [selfForm]
    field_simp
    ring
  · have h := ((h22.sub h12).sub h21).add h11
    norm_num at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hp : 0 < t := ht
    simp only [selfForm]
    field_simp
    ring

end Sun518

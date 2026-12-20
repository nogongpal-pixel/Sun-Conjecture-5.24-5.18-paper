import Sun518.MomentDefs
import Mathlib.Analysis.Calculus.Taylor

/-! # Right-hand differences of the moment vector -/

noncomputable section
open Asymptotics Filter Topology
namespace Sun518

theorem finite_mom_tendsto
    (hv : ∀ i : ℕ, (fun t => mom t i - (vec 0 i + t*vec 1 i + t^2*vec 2 i))
      =O[𝓝[>] (0:ℝ)] (fun t => t^3)) (i : ℕ) :
    Tendsto (fun x : ℝ => mom x i) (𝓝[>] 0) (𝓝 (vec 0 i)) ∧
    Tendsto (fun x : ℝ => (mom (2*x) i - mom x i)/x) (𝓝[>] 0) (𝓝 (vec 1 i)) ∧
    Tendsto (fun x : ℝ => (mom (3*x) i - 2*mom (2*x) i + mom x i)/(2*x^2))
      (𝓝[>] 0) (𝓝 (vec 2 i)) := by
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hr := ((hv i).trans_isLittleO ((isLittleO_pow_pow (by decide : 2 < 3)).mono
    nhdsWithin_le_nhds)).tendsto_div_nhds_zero
  have hr' (a : ℝ) (ha : 0 < a) :
      Tendsto (fun x : ℝ => (mom (a*x) i - (vec 0 i + a*x*vec 1 i + (a*x)^2*vec 2 i))/x^2)
        (𝓝[>] 0) (𝓝 0) := by
    have hax : Tendsto (fun x : ℝ => a*x) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hx.const_mul a, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x h
      exact mul_pos ha h
    have h := (hr.comp hax).const_mul (a^2)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x h
    have hx' : 0 < x := h
    simp only [Function.comp_apply]
    field_simp
  have h₂ := hr' 2 (by norm_num)
  have h₃ := hr' 3 (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have h := (((tendsto_const_nhds (x := vec 0 i)).add (hx.mul_const (vec 1 i))).add
      ((hx.pow 2).mul_const (vec 2 i))).add ((hx.pow 2).mul hr)
    norm_num only [zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true, zero_mul, add_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x h
    have hx' : 0 < x := h
    field_simp
    ring
  · have h := ((tendsto_const_nhds (x := vec 1 i)).add
      (hx.mul_const (3*vec 2 i))).add (hx.mul (h₂.sub hr))
    simp only [zero_mul, add_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x h
    have hx' : 0 < x := h
    field_simp
    ring
  · have h := (tendsto_const_nhds (x := vec 2 i)).add
      (((h₃.sub (h₂.const_mul 2)).add hr).div_const 2)
    simp only [mul_zero, sub_zero, add_zero, zero_div] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x h
    have hx' : 0 < x := h
    field_simp
    ring

end Sun518

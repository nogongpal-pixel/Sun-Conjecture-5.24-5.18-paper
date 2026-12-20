import Sun524.Defs

/-! # Extending the antiperiodic function from a vertical strip

Translate each argument into the strip `1 ≤ re z < 2`. The overlap identity
then allows any fixed translate with real part in `(0, 3)` to be used near
that argument, so differentiability holds also across the integer lines.
-/

namespace Sun524

open Filter Set
open scoped Topology

private noncomputable def shiftIndex (z : ℂ) : ℤ := ⌊z.re⌋ - 1

private theorem shiftIndex_bounds (z : ℂ) :
    1 ≤ (z - shiftIndex z).re ∧ (z - shiftIndex z).re < 2 := by
  simp only [shiftIndex, Complex.sub_re, Complex.intCast_re, Int.cast_sub, Int.cast_one, Complex.one_re]
  constructor <;> linarith [Int.floor_le z.re, Int.lt_floor_add_one z.re]

private noncomputable def translate (f : ℂ → ℂ) (n : ℤ) (z : ℂ) : ℂ :=
  (-1 : ℂ)^n * f (z - n)

private theorem translate_step (f : ℂ → ℂ)
    (hp : ∀ z : ℂ, 0 < z.re → z.re < 2 → f (z+1) = -f z)
    (z : ℂ) (n : ℤ) (hl : 0 < (z - (↑(n+1) : ℂ)).re) (hu : (z - n).re < 3) :
    translate f n z = translate f (n+1) z := by
  have h : (z - (↑(n+1) : ℂ)).re < 2 := by
    simp only [Complex.sub_re, Complex.intCast_re, Int.cast_add, Int.cast_one, Complex.add_re, Complex.one_re] at *
    linarith
  have he := hp _ hl h
  rw [show z - (↑(n+1) : ℂ) + 1 = z - n by push_cast; ring] at he
  rw [translate, translate, he, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]
  ring

/-- Every other valid shift differs from the central shift by at most one. -/
private theorem translate_eq (f : ℂ → ℂ)
    (hp : ∀ z : ℂ, 0 < z.re → z.re < 2 → f (z+1) = -f z)
    (z : ℂ) (n : ℤ) (hl : 0 < (z - n).re) (hu : (z - n).re < 3) :
    translate f (shiftIndex z) z = translate f n z := by
  obtain ⟨ha, hb⟩ := shiftIndex_bounds z
  have hdiff : n < shiftIndex z + 2 ∧ shiftIndex z < n + 2 := by
    simp only [Complex.sub_re, Complex.intCast_re] at ha hb hl hu
    constructor
    · exact_mod_cast (show (n : ℝ) < shiftIndex z + 2 by linarith)
    · exact_mod_cast (show (shiftIndex z : ℝ) < n + 2 by linarith)
  rcases (show n = shiftIndex z ∨ n = shiftIndex z + 1 ∨ shiftIndex z = n + 1 by omega) with
    e | e | e
  · rw [e]
  · rw [e] at hl ⊢
    exact translate_step f hp z _ hl (by linarith)
  · rw [e] at ha ⊢
    exact (translate_step f hp z n (by linarith) hu).symm

/-- Holomorphic antiperiodic extension from a strip of width three. -/
theorem extend_anti (f : ℂ → ℂ)
    (hd : ∀ z : ℂ, 0 < z.re → z.re < 3 → DifferentiableAt ℂ f z)
    (hp : ∀ z : ℂ, 0 < z.re → z.re < 2 → f (z+1) = -f z) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ z : ℂ, F (z+1) = -F z) ∧
      (∀ z : ℂ, 0 < z.re → z.re < 3 → F z = f z) := by
  refine ⟨fun z => translate f (shiftIndex z) z, ?_, ?_, ?_⟩
  · intro z
    let n := shiftIndex z
    have h : (z - n).re ∈ Ioo 0 3 := by
      obtain ⟨ha, hb⟩ := shiftIndex_bounds z
      exact ⟨lt_of_lt_of_le zero_lt_one ha, lt_trans hb (by norm_num)⟩
    have ht : DifferentiableAt ℂ (translate f n) z :=
      ((hd _ h.1 h.2).comp z (differentiableAt_id.sub_const (n : ℂ))).const_mul _
    apply ht.congr_of_eventuallyEq
    have hc : ContinuousAt (fun w : ℂ => (w - n).re) z := by fun_prop
    filter_upwards [hc.eventually_mem (Ioo_mem_nhds h.1 h.2)] with w hw
    exact translate_eq f hp w n hw.1 hw.2
  · intro z
    have he : shiftIndex (z+1) = shiftIndex z + 1 := by
      rw [shiftIndex, shiftIndex, Complex.add_re, Complex.one_re, Int.floor_add_one]
      omega
    simp only [he, translate, Int.cast_add, Int.cast_one, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
      zpow_one, add_sub_add_right_eq_sub]
    ring
  · intro z hl hu
    simpa only [translate, zpow_zero, Int.cast_zero, sub_zero, one_mul] using
      translate_eq f hp z 0 (by simpa using hl) (by simpa using hu)

end Sun524

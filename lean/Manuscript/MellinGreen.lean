import Manuscript.Mellin
import Manuscript.MellinUpper

/-! # The Mellin recurrence from the two endpoint values of Green's form -/

open Filter Topology Set Real intervalIntegral
namespace Sun518.MS

private theorem mellin_regular (t q : ℝ) (hq : 0 < q) :
    Regular (fun x => x^t) q :=
  fun i _ => (((Real.hasDerivAt_rpow_const (p := t) (.inl hq.ne')).const_mul (t^i)).congr_of_eventuallyEq
    (f₁ := theta^[i] (fun y => y^t)) ((eventually_gt_nhds hq).mono
      (fun y hy => mellin_jet t y hy i))).differentiableAt

private theorem mellin_deriv (t q : ℝ) (hq : 0 < q) (hh : Hom delta q) :
    HasDerivAt (fun x => pair x (jet (fun y => y^t) x) (jet delta x))
      (t^3*(q^(t-1)*delta q) - A t * (q^(t+1-1)*delta q)) q := by
  refine (green hq (mellin_regular t q hq) hh.1).congr_deriv ?_
  rw [hh.2, op, mellin_jet t q hq, mellin_jet t q hq, mellin_jet t q hq, mellin_jet t q hq, A,
    add_sub_cancel_right, rpow_sub_one hq.ne']
  field_simp
  ring

private theorem mellin_lower (t : ℝ)
    (hd : ∀ i : ℕ, i ≤ 2 → Tendsto (fun q => q^t * jet delta q i) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun q => pair q (jet (fun x => x^t) q) (jet delta q)) (𝓝[>] 0) (𝓝 0) := by
  have hq : Tendsto (fun q : ℝ => q) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h₁ := (hq.const_sub 1).mul
    ((((hd 0 (by decide)).const_mul (t^2)).sub
      ((hd 1 (by decide)).const_mul t)).add (hd 2 (by decide)))
  have h₂ := (hq.div_const 2).mul (((hd 0 (by decide)).const_mul t).add (hd 1 (by decide)))
  have h := (h₁.sub h₂).sub (((hq.const_mul 5).div_const 36).mul (hd 0 (by decide)))
  simp only [mul_zero, sub_zero, add_zero] at h
  refine h.congr' (Eventually.mono self_mem_nhdsWithin fun q hq => ?_)
  simp only [pair, mellin_jet t q hq, pow_zero, pow_one, one_mul, mul_assoc]

section

variable (hh : ∀ q : ℝ, 0 < q → q < 1 → Hom delta q)
    (hd : ∀ i : ℕ, i ≤ 2 → ∀ t : ℝ, 0 < t →
      Tendsto (fun q => q^t * jet delta q i) (𝓝[>] 0) (𝓝 0))
    (hint : ∀ t : ℝ, 0 < t →
      IntervalIntegrable (fun q => q^(t-1)*delta q) MeasureTheory.volume 0 1)

include hh hd hint

theorem mellin_recurrence (t : ℝ) (ht : 0 < t) : t^3 * I delta t = A t * I delta (t+1) := by
  have h₁ := (hint t ht).const_mul (t^3)
  have h₂ := (hint (t+1) (by positivity)).const_mul (A t)
  have h := integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun q hq => mellin_deriv t q hq.1 (hh q hq.1 hq.2)) (h₁.sub h₂)
    (mellin_lower t (fun i hi => hd i hi t ht)) (mellin_upper t)
  rw [integral_sub h₁ h₂, integral_const_mul, integral_const_mul, sub_zero, sub_eq_zero] at h
  exact h

end

end Sun518.MS

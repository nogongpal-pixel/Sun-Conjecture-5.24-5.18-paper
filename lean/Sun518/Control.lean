import Sun518.Schwarz
import Sun518.FluxCont
import Sun518.DecayIntegral
import Sun518.FluxBound

/-!
# Cancellation under the regularized integrals

Project the real integrands at the six sample points, apply the Schwarz
estimate on each complex disk, and integrate the common majorant.
-/

open Filter Topology Asymptotics Metric

namespace Sun518

private theorem integral_control
    (f : ℝ → ℝ → ℝ → ℕ → ℝ) (F : ℂ → ℝ → ℝ → ℕ → ℂ)
    (hint : ∀ (s t H : ℝ), 64 ≤ H → ∀ N : ℕ,
      IntervalIntegrable (fun h => f s t h N) MeasureTheory.volume 64 H)
    (hbound : ∃ K : ℝ, 0 < K ∧ ∀ (t h : ℝ) (N : ℕ),
      0 ≤ t → t < 1/16 → 64 ≤ h → 1 ≤ N → ∀ z : ℂ, ‖z‖ < 1/16 →
        DifferentiableAt ℂ (fun y => F y t h N) z ∧ ‖F z t h N‖ ≤ K * (h-63)^(-(3/2):ℝ))
    (hreal : ∀ (s t h : ℝ) (N : ℕ), 0 ≤ s → s < 1/16 → 0 ≤ t → t < 1/16 →
      64 ≤ h → 1 ≤ N → F s t h N = (f s t h N : ℂ)) :
    Controlled (fun s t z => ∫ h in (64:ℝ)..z.2, f s t h z.1) := by
  intro n c hc y hy
  obtain ⟨K, hK, hb⟩ := hbound
  obtain ⟨C, hC, hp⟩ := proj_bound n c hc
  apply IsBigO.of_bound (C*K*2)
  rw [rays, eventually_curry_iff]
  filter_upwards [hy, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/96))] with x ht hx hx'
  change 0 < x at hx
  change x < 1/96 at hx'
  filter_upwards [mesh_fst.eventually (eventually_ge_atTop 1),
    mesh_snd.eventually (eventually_ge_atTop 64)] with z hN hH
  let g : Fin 6 → ℝ → ℝ := fun i h => c i * f (pt i*x) (y x) h z.1
  have hi (i : Fin 6) (_ : i ∈ Finset.univ) :
      IntervalIntegrable (g i) MeasureTheory.volume 64 z.2 :=
    (hint _ _ _ hH z.1).const_mul _
  have hi' : IntervalIntegrable (fun h => ∑ i, g i h) MeasureTheory.volume 64 z.2 := by
    simpa only [Finset.sum_apply] using IntervalIntegrable.sum Finset.univ hi
  have hproj (h : ℝ) (hh : 64 ≤ h) :
      ‖∑ i, g i h‖ ≤ C*K*x^n * (h-63)^(-(3/2):ℝ) := by
    have hpos : 0 < h-63 := by linarith
    have hd := hb (y x) h z.1 ht.1 ht.2 hh hN
    have h₁ := hp (fun w => F w (y x) h z.1) (K * (h-63)^(-(3/2):ℝ)) (by positivity)
      (fun w hw => (hd w (mem_ball_zero_iff.mp hw)).1.differentiableWithinAt)
      (fun w hw => (hd w (mem_ball_zero_iff.mp hw)).2) x hx hx'
    have e : ((∑ i, g i h : ℝ) : ℂ) =
        ∑ i, (c i : ℂ) * F (pt i * (x:ℂ)) (y x) h z.1 := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hl := mul_pos (pt_pos i) hx
      have hu : pt i * x < 1/16 := by nlinarith [pt_le i]
      rw [← Complex.ofReal_mul, hreal _ _ _ _ hl.le hu ht.1 ht.2 hh hN]
      exact Complex.ofReal_mul _ _
    rw [← Complex.norm_real, e]
    exact h₁.trans_eq (by ring)
  have h₂ := norm_integral_le_decay hH (by positivity : 0 ≤ C*K*x^n) hi' hproj
  rw [intervalIntegral.integral_finset_sum hi] at h₂
  simp only [g, intervalIntegral.integral_const_mul] at h₂
  dsimp only [proj]
  rw [Real.norm_of_nonneg (pow_nonneg hx.le n)]
  exact h₂.trans_eq (by ring)

theorem IX_control : Controlled IX :=
  integral_control fi fiC fi_int fiC_bound fiC_real

theorem CX_control : Controlled CX :=
  integral_control fc fcC fc_int fcC_bound fcC_real

end Sun518

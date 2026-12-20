import Sun518.Coeff
import Sun518.CoeffBound
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv

/-! # Holomorphic interpolation of all moments at the common point -/

noncomputable section
namespace Sun518

open Filter Topology

private def momC (z : ℂ) (j : ℕ) : ℂ :=
  (u:ℂ)^z * ∑' n : ℕ, bC z n * (u:ℂ)^n * ((n:ℂ)+z)^j

private theorem momC_real (t : ℝ) (ht : -(1/16:ℝ) < t) (j : ℕ) :
    momC t j = (mom t j : ℂ) := by
  rw [momC, mom, Complex.ofReal_tsum, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp [bC_real t ht, w, Real.rpow_add (by norm_num [u] : 0 < u), Real.rpow_natCast,
    Complex.ofReal_cpow (by norm_num [u] : 0 ≤ u)]
  ring

private theorem analytic_momC (j : ℕ) : AnalyticAt ℂ (fun z => momC z j) 0 := by
  obtain ⟨d, hs, hb⟩ := bC_bound
  obtain ⟨D, hD⟩ := hs.tendsto_atTop_zero.bddAbove_range
  have hg := (summable_pow_mul_geometric_of_norm_lt_one j
    (r := u) (by norm_num [u])).mul_left (D / u)
  have ho : IsOpen {z : ℂ | ‖z‖ < 1/16} := isOpen_lt continuous_norm continuous_const
  refine DifferentiableOn.analyticAt (s := {z : ℂ | ‖z‖ < 1/16}) ?_
    (ho.mem_nhds (by simp))
  refine DifferentiableOn.mul (a := fun z => (u:ℂ)^z)
    (by fun_prop (disch := exact Or.inl (by norm_num [u])))
    (Complex.differentiableOn_tsum_of_summable_norm
      (F := fun n z => bC z n * (u:ℂ)^n * ((n:ℂ)+z)^j)
      ((summable_nat_add_iff 1).2 hg) ?_ ho ?_)
  · exact fun n z hz => (((bC_diff n z hz).mul_const _).mul
      ((differentiableAt_id.const_add _).pow _)).differentiableWithinAt
  intro n z hz
  have h₁ := (hb n z hz).trans (hD (Set.mem_range_self n))
  have h₂ : ‖(n:ℂ)+z‖ ≤ (n:ℝ)+1 :=
    norm_add_le_of_le (Complex.norm_natCast n).le ((show ‖z‖ < 1/16 from hz).le.trans (by norm_num))
  refine (norm_mul_le_of_le (norm_mul_le_of_le h₁ le_rfl)
    ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) h₂ j))).trans_eq ?_
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by norm_num [u] : 0 ≤ u),
    Nat.cast_succ, pow_succ]
  field_simp [show u ≠ 0 by norm_num [u]]

theorem mom_smooth (j : ℕ) : ContDiffAt ℝ 6 (fun t => mom t j) 0 := by
  have hc : ContDiffAt ℂ 6 (fun z => momC z j) ↑(0:ℝ) := by
    simpa only [Complex.ofReal_zero] using (analytic_momC j).contDiffAt (n := 6)
  refine hc.real_of_complex.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds (by norm_num : -(1/16:ℝ) < 0)] with t ht
  rw [momC_real t ht, Complex.ofReal_re]

end Sun518

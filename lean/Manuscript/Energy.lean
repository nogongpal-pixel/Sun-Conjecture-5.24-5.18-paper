import Manuscript.EnergyBound
import Manuscript.Telescope
import Mathlib.Analysis.Normed.Group.Tannery

/-! # The infinite triangular sum and its vanishing at infinity -/

noncomputable section
open Filter Topology Set Finset
namespace Sun518.MS

private theorem geom_majorant (k : ℕ) (C : ℝ) :
    Summable (fun n : ℕ => C * ((n:ℝ)+1)^k * u^n) := by
  have h := (summable_pow_mul_geometric_of_norm_lt_one k (r := u)
    (by norm_num [u])).mul_left (C/u)
  refine ((summable_nat_add_iff 1).mpr h).congr fun n => ?_
  rw [Nat.cast_succ, pow_succ]
  have hu : 0 < u := by norm_num [u]
  field_simp

/-- A bound for each cell and each diagonal term, independent of h. -/
theorem energy_terms_bound (t : ℝ) (ht : 0 < t) :
    ∃ C : ℝ, ∀ h : ℝ, 64 ≤ h → ∀ m n : ℕ, n ≤ m →
      ‖cell t h m n‖ ≤ C*((m:ℝ)+1)^2*u^m ∧ ‖diag t h m‖ ≤ C*((m:ℝ)+1)^2*u^m := by
  obtain ⟨B,hB,hK⟩ := energy_kernel_bound
  refine ⟨B*(1+t)^2, fun h hh m n hn => ?_⟩
  have hr := r_pos h hh
  have hp := p_pos h hh
  have hu : 0 < u := by norm_num [u]
  have hwr : w t (r h) m ≤ u^m :=
    (weight_le_pow ht.le hr ((r_le_u h hh).trans (by norm_num [u])) m).trans
      (pow_le_pow_left₀ hr.le (r_le_u h hh) m)
  have hwp (k : ℕ) : w t (p h) k ≤ 1 :=
    (weight_le_pow ht.le hp (p_le_one h hh) k).trans (pow_le_one₀ hp.le (p_le_one h hh))
  have hK' := hK h (m+t) (n+t) (((m:ℝ)+1)*(1+t)) hh (by positivity)
    (by gcongr) (by nlinarith [mul_nonneg (Nat.cast_nonneg m) ht.le])
    (one_le_mul_of_one_le_of_one_le (by simp) (by linarith))
  have he (k : ℕ) (v : ℝ) (hv : ‖v‖ ≤ B * (((m:ℝ)+1)*(1+t))^2) :
      ‖w t (r h) m * w t (p h) k * v‖ ≤ B*(1+t)^2*((m:ℝ)+1)^2*u^m := by
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (weight_pos ht.le hr m).le,
      Real.norm_of_nonneg (weight_pos ht.le hp k).le]
    refine (mul_le_mul (mul_le_mul hwr (hwp k) (weight_pos ht.le hp k).le (by positivity))
      hv (norm_nonneg v) (by positivity)).trans_eq ?_
    ring
  exact ⟨he n _ hK'.1, he m _ hK'.2⟩

theorem energy_majorant (t : ℝ) (ht : 0 < t) :
    ∃ d : ℕ → ℝ, Summable d ∧ ∀ h : ℝ, 64 ≤ h → ∀ m, ‖energyRow t h m‖ ≤ d m := by
  obtain ⟨C,hC⟩ := energy_terms_bound t ht
  refine ⟨_, (geom_majorant 3 C).add (geom_majorant 2 C), fun h hh m => ?_⟩
  refine (norm_add_le _ _).trans (add_le_add ?_ (hC h hh m m le_rfl).2)
  refine ((norm_sum_le _ _).trans (sum_le_card_nsmul (range (m+1)) _
    (C*((m:ℝ)+1)^2*u^m) (fun n hn => (hC h hh m n (Nat.le_of_lt_succ
      (mem_range.mp hn))).1))).trans_eq ?_
  rw [card_range, nsmul_eq_mul, Nat.cast_succ]
  ring

theorem energy_limit (t : ℝ) (ht : 0 < t) (h : ℝ) (hh : 64 ≤ h) :
    Tendsto (tri t h) atTop (𝓝 (energy t h)) := by
  obtain ⟨d,hd,hb⟩ := energy_majorant t ht
  exact (hd.of_norm_bounded (hb h hh)).tendsto_sum_tsum_nat

theorem energy_uniform (t : ℝ) (ht : 0 < t) :
    TendstoUniformlyOn (fun N h => tri t h N) (energy t) atTop (Ici 64) := by
  obtain ⟨d,hd,hb⟩ := energy_majorant t ht
  have hu := tendstoUniformlyOn_tsum (s := Ici 64) (f := fun m h => energyRow t h m)
    hd (fun m h hh => hb h hh m)
  exact fun s hs => tendsto_finset_range.eventually (hu s hs)

theorem energy_cont (t : ℝ) (ht : 0 < t) (h : ℝ) (hh : 64 ≤ h) :
    ContinuousWithinAt (energy t) (Ici 64) h := by
  exact (energy_uniform t ht).continuousOn
    (Eventually.of_forall fun N x hx => (triangle_deriv ht hx N).continuousAt.continuousWithinAt) h hh

theorem energy_top (t : ℝ) (ht : 0 < t) : Tendsto (energy t) atTop (𝓝 0) := by
  obtain ⟨d,hd,hb⟩ := energy_majorant t ht
  have hm (m : ℕ) : Tendsto (fun h => energyRow t h m) atTop (𝓝 0) := by
    have hc := tendsto_finset_sum (f := fun n h => cell t h m n) (a := fun _ => 0)
      (range (m+1)) (fun n _ => cell_top t t ht ht.le m n)
    simpa only [sum_const_zero, add_zero] using hc.add (diag_top t ht m)
  simpa only [tsum_zero] using
    (tendsto_tsum_of_dominated_convergence (f := energyRow t) (g := fun _ => 0) hd hm
      ((eventually_ge_atTop (64:ℝ)).mono hb))

end Sun518.MS

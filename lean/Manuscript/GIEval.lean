import Manuscript.GIDefs
import Manuscript.Gauss
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Evaluation of the auxiliary Gauss moments

Iteration of the moment recurrence gives a finite product. Euler's limit
formula identifies the normalized product and a geometric majorant
squeezes the remaining shifted moment. No branch identity is used.
-/

noncomputable section
open Real Filter Topology MeasureTheory Set
namespace Sun518.MS

theorem GH_bounds (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) : 1 ≤ GH x ∧ GH x ≤ 1/x := by
  have hy := sub_nonneg.mpr hx.2
  have hy' : 1 - x < 1 := sub_lt_self _ hx.1
  have h := (H_sum (1-x) (by rwa [abs_of_nonneg hy])).summable
  have hgeo := summable_geometric_of_lt_one hy hy'
  constructor
  · simpa [GH, H, gaussCoeff_zero] using
      h.le_tsum 0 (fun j _ => mul_nonneg (gaussCoeff_pos j).le (pow_nonneg hy _))
  · simpa [GH, H, tsum_geometric_of_lt_one hy hy', one_div] using
      h.tsum_le_tsum (fun j => mul_le_of_le_one_left (pow_nonneg hy _) (gaussCoeff_le_one j)) hgeo

private theorem GI_bounds
    (hi : ∀ t : ℝ, 0 < t → IntervalIntegrable (fun x => x^(t-1)*GH x) volume 0 1)
    (s : ℝ) (hs : 0 < s) : 1/(s+1) ≤ GI (s+1) ∧ GI (s+1) ≤ 1/s := by
  have hp (r : ℝ) (hr : 0 < r) :
      IntervalIntegrable (fun x => x^(r-1)) volume 0 1 ∧
      (∫ x in (0:ℝ)..1, x^(r-1)) = 1/r := by
    have hr' : -1 < r-1 := by linarith
    exact ⟨intervalIntegral.intervalIntegrable_rpow' hr', by
      rw [integral_rpow (Or.inl hr'), sub_add_cancel, one_rpow, zero_rpow hr.ne', sub_zero]⟩
  have hs' : 0 < s + 1 := by positivity
  rw [GI, ← (hp (s+1) hs').2, ← (hp s hs).2]
  constructor
  · refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (hp (s+1) hs').1
      (hi _ hs') fun x hx => ?_
    exact le_mul_of_one_le_right (Real.rpow_nonneg hx.1.le _) (GH_bounds x ⟨hx.1,hx.2.le⟩).1
  · refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (hi _ hs')
      (hp s hs).1 fun x hx => ?_
    exact (mul_le_mul_of_nonneg_left (GH_bounds x ⟨hx.1,hx.2.le⟩).2 (rpow_nonneg hx.1.le _)).trans_eq
      (by rw [add_sub_cancel_right, rpow_sub_one hx.1.ne', one_div, div_eq_mul_inv])

private theorem ratio_limit (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => (n:ℝ)*(1/(c+n))) atTop (𝓝 1) := by
  have h := ((tendsto_atTop_add_const_left atTop c
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop c).const_sub 1
  rw [sub_zero] at h
  refine h.congr fun n => ?_
  have hpos : 0 < c + (n:ℝ) := by positivity
  field_simp
  exact add_sub_cancel_left _ _

private theorem n_GI_limit
    (hi : ∀ t : ℝ, 0 < t → IntervalIntegrable (fun x => x^(t-1)*GH x) volume 0 1)
    (t : ℝ) (ht : 0 < t) : Tendsto (fun n : ℕ => (n:ℝ)*GI (t+n+1)) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (ratio_limit (t+1) (by positivity)) (ratio_limit t ht) ?_ ?_
  · filter_upwards with n
    rw [add_right_comm t 1]
    exact mul_le_mul_of_nonneg_left (GI_bounds hi (t+n) (by positivity)).1 (Nat.cast_nonneg _)
  · filter_upwards with n
    exact mul_le_mul_of_nonneg_left (GI_bounds hi (t+n) (by positivity)).2 (Nat.cast_nonneg _)

private theorem GI_product
    (hrec : ∀ t : ℝ, 0 < t → t^2*GI t = (t+1/6)*(t+5/6)*GI (t+1))
    (t : ℝ) (ht : 0 < t) (n : ℕ) :
    GI t * rising t n ^ 2 = rising (t+1/6) n * rising (t+5/6) n * GI (t+n) := by
  induction n with
  | zero => simp [rising]
  | succ n ih =>
    have hg := hrec (t+n) (by positivity)
    have hstep (x : ℝ) : rising x (n+1) = rising x n * (x+n) := Finset.prod_range_succ _ _
    rw [hstep, hstep, hstep, Nat.cast_succ, ← add_assoc t, mul_pow, ← mul_assoc, ih]
    linear_combination rising (t+1/6) n * rising (t+5/6) n * hg

theorem GI_eq
    (hrec : ∀ t : ℝ, 0 < t → t^2*GI t = (t+1/6)*(t+5/6)*GI (t+1))
    (hi : ∀ t : ℝ, 0 < t → IntervalIntegrable (fun x => x^(t-1)*GH x) volume 0 1)
    (t : ℝ) (ht : 0 < t) :
    GI t = Real.Gamma t ^ 2 / (Real.Gamma (t+1/6)*Real.Gamma (t+5/6)) := by
  have hg := ((GammaSeq_tendsto_Gamma t).pow 2).div
    ((GammaSeq_tendsto_Gamma (t+1/6)).mul (GammaSeq_tendsto_Gamma (t+5/6)))
    (mul_ne_zero (Gamma_pos_of_pos (by positivity)).ne' (Gamma_pos_of_pos (by positivity)).ne')
  have h := hg.mul (n_GI_limit hi t ht)
  rw [mul_one] at h
  refine tendsto_nhds_unique tendsto_const_nhds (h.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hx : 0 < (n:ℝ) := by positivity
  have hr (x : ℝ) (hx : 0 < x) : 0 < rising x (n+1) := Finset.prod_pos fun k _ => by positivity
  have hγ (x : ℝ) : GammaSeq x n = (n:ℝ)^x * n.factorial / rising x (n+1) := rfl
  have hp : (n:ℝ)^(t+1/6) * (n:ℝ)^(t+5/6) = ((n:ℝ)^t)^2 * n := by
    rw [← rpow_add hx, show t+1/6+(t+5/6)=t+t+1 by ring, rpow_add_one hx.ne', rpow_add hx, sq]
  have hprod := GI_product hrec t ht (n+1)
  rw [Nat.cast_succ, ← add_assoc] at hprod
  simp only [Pi.div_apply, hγ]
  rw [div_mul_div_comm, mul_mul_mul_comm ((n:ℝ)^(t+1/6)) _ ((n:ℝ)^(t+5/6)), hp]
  have hn₀ := hr t ht
  field_simp at hprod ⊢
  exact hprod.symm

end Sun518.MS

import Manuscript.LogIntegral

/-! # Asymptotic moments of logarithmic solutions -/

noncomputable section
open Real Filter Topology Asymptotics MeasureTheory Set
namespace Sun518.MS

private theorem majorant_integrable :
    IntervalIntegrable (fun q => 1 + |L q|^2) volume 0 1728 := by
  have h := (log_moment (show (0:ℝ) < 1 by norm_num) 2).1
  norm_num [Nat.factorial] at h
  refine IntervalIntegrable.congr ?_
    ((intervalIntegrable_const (c := (1:ℝ))).add (h.const_mul 3456))
  intro q hq
  rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1728)] at hq
  have hq₀ : 0 < q := hq.1
  dsimp only [density, L]
  rw [one_mul, exp_log (by positivity), sq_abs]
  field_simp
  ring

theorem remainder_integrable {g : ℝ → ℝ} {b : ℝ} (hg : ContinuousOn g (Ioc 0 1))
    (ha : g =O[𝓝[>] (0:ℝ)] (fun q => q*(1+|L q|^2))) (hb : 0 < b) (hb' : b ≤ 1) :
    IntervalIntegrable (fun q => g q / q) volume 0 b := by
  obtain ⟨C,hC⟩ := isBigO_iff.mp ha
  obtain ⟨a,ha₀,ha⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hC
  let r := min a b
  have hr : 0 < r := lt_min (mem_Ioi.mp ha₀) hb
  have hrb : r ≤ b := min_le_right _ _
  have hcont : ContinuousOn (fun q => g q / q) (Ioc 0 1) :=
    hg.div continuousOn_id (fun _ hq => hq.1.ne')
  have htail : IntervalIntegrable (fun q => g q / q) volume r b :=
    (hcont.mono (show uIcc r b ⊆ Ioc 0 1 by
      rw [uIcc_of_le hrb]
      exact fun q hq => ⟨hr.trans_le hq.1, hq.2.trans hb'⟩)).intervalIntegrable
  refine IntervalIntegrable.trans ?_ htail
  have hm := (subinterval majorant_integrable le_rfl hr.le (by linarith)).const_mul C
  refine hm.mono_fun' ?_ ?_
  · rw [uIoc_of_le hr.le]
    exact (hcont.mono (Ioc_subset_Ioc_right (hrb.trans hb'))).aestronglyMeasurable measurableSet_Ioc
  rw [uIoc_of_le hr.le]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
  have h : ‖g q‖ ≤ C * ‖q*(1+|L q|^2)‖ := ha ⟨hq.1,hq.2.trans (min_le_left _ _)⟩
  have hq₀ : 0 < q := hq.1
  rw [norm_div, norm_of_nonneg hq₀.le, div_le_iff₀ hq₀]
  rw [norm_of_nonneg (by positivity : 0 ≤ q*(1+|L q|^2))] at h
  exact h.trans_eq (by ring)

private theorem L_cont : ContinuousOn L (Ioi 0) :=
  (continuousOn_id.div_const 1728).log fun q hq =>
    div_ne_zero (mem_Ioi.mp hq).ne' (by norm_num)

private theorem density_mul_bound {t q : ℝ} (ht : 0 < t) (hq : 0 < q) (hq' : q ≤ 1728)
    (y : ℝ) : ‖density t q * y‖ ≤ ‖y/q‖ := by
  simpa only [norm_eq_abs, abs_mul, abs_inv, abs_div, abs_of_pos hq, one_div, div_eq_mul_inv, mul_one, mul_comm] using
    mul_le_mul_of_nonneg_right (density_upper ht hq hq') (abs_nonneg y)



private theorem remainder_density {g : ℝ → ℝ} {b t : ℝ} (hg : ContinuousOn g (Ioc 0 1))
    (hi : IntervalIntegrable (fun q => g q / q) volume 0 b)
    (hb : 0 < b) (hb' : b ≤ 1) (ht : 0 < t) :
    IntervalIntegrable (fun q => density t q * g q) volume 0 b := by
  have hd : ContinuousOn (density t) (Ioi 0) :=
    (continuous_exp.comp_continuousOn ((continuousOn_const (c := t)).mul L_cont)).div continuousOn_id (fun _ h => (mem_Ioi.mp h).ne')

  refine hi.mono_fun ?_ ?_
  · rw [uIoc_of_le hb.le]
    exact ((hd.mono Ioc_subset_Ioi_self).mul (hg.mono (Ioc_subset_Ioc_right hb'))).aestronglyMeasurable
      measurableSet_Ioc
  rw [uIoc_of_le hb.le]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
  exact density_mul_bound ht hq.1 (by linarith [hq.2]) _

theorem phi_integrable {φ : ℝ → ℝ} {j : ℕ} {b t : ℝ} (hc : ContinuousOn φ (Ioc 0 1))
    (ha : (fun q => φ q - L q^j / j.factorial) =O[𝓝[>] (0:ℝ)] (fun q => q*(1+|L q|^2)))
    (hb : 0 < b) (hb' : b ≤ 1) (ht : 0 < t) :
    IntervalIntegrable (fun q => density t q * φ q) volume 0 b := by
  have h := hc.sub (((L_cont.mono Ioc_subset_Ioi_self).pow j).div_const (j.factorial:ℝ))
  have h₁ := remainder_density h (remainder_integrable h ha hb hb') hb hb' ht
  have h₂ := subinterval (log_moment ht j).1 le_rfl hb.le (by linarith)
  exact IntervalIntegrable.congr (fun q _ => by ring) (h₁.add h₂)


private theorem integral_bound {f : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1728) (hi : IntervalIntegrable (fun q => f q / q) volume a b) :
    (fun t => ∫ q in a..b, density t q * f q) =O[𝓝[>] (0:ℝ)] (fun _ => (1:ℝ)) := by
  apply IsBigO.of_bound (∫ q in a..b, ‖f q / q‖)
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [norm_one, mul_one]
  exact intervalIntegral.norm_integral_le_of_norm_le hab
    (Eventually.of_forall fun q hq => density_mul_bound ht (ha.trans_lt hq.1) (hq.2.trans hb) _) hi.norm

/-- Extending each leading term to 1728 only changes its integral by a bounded
amount. The integral of the remainder is bounded independently of the shift. -/
theorem phi_expansion {φ : ℝ → ℝ} {j : ℕ} {b : ℝ} (hc : ContinuousOn φ (Ioc 0 1))
    (ha : (fun q => φ q - L q^j / j.factorial) =O[𝓝[>] (0:ℝ)] (fun q => q*(1+|L q|^2)))
    (hb : 0 < b) (hb' : b ≤ 1) (hj : j ≤ 2) :
    (fun t => t^3 * (∫ q in (0:ℝ)..b, density t q * φ q) - (-1:ℝ)^j * t^(2-j))
      =O[𝓝[>] (0:ℝ)] (fun t => t^3) := by
  have h := hc.sub (((L_cont.mono Ioc_subset_Ioi_self).pow j).div_const (j.factorial:ℝ))
  have hb₁ : b ≤ 1728 := by linarith
  have herr := integral_bound le_rfl hb.le hb₁ (remainder_integrable h ha hb hb')
  have hsub : uIcc b 1728 ⊆ Ioi 0 := by
    rw [uIcc_of_le hb₁]
    exact fun q hq => hb.trans_le hq.1
  have htail := integral_bound (f := fun q => L q^j / j.factorial) hb.le hb₁ le_rfl
    ((((L_cont.mono hsub).pow j).div_const _).div continuousOn_id
      (fun _ hq => (mem_Ioi.mp (hsub hq)).ne')).intervalIntegrable
  refine ((isBigO_refl (fun t : ℝ => t^3) _).mul (herr.sub htail)).congr' ?_
    (Eventually.of_forall fun _ => mul_one _)
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  obtain ⟨hi, hv⟩ := log_moment ht j
  have hi₁ := subinterval hi le_rfl hb.le hb₁
  have hi₂ := subinterval hi hb.le hb₁ le_rfl
  simp only [mul_sub (density t _)]
  rw [intervalIntegral.integral_sub (phi_integrable hc ha hb hb' ht) hi₁,
    sub_sub, intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, hv]
  have he : t^3 * ((-1:ℝ)^j/t^(j+1)) = (-1:ℝ)^j * t^(2-j) := by
    rw [← mul_div_assoc, div_eq_iff (by positivity : t^(j+1) ≠ 0),
      mul_assoc, ← pow_add, show 2-j+(j+1) = 3 by omega, mul_comm]
  rw [mul_sub, he]

end Sun518.MS

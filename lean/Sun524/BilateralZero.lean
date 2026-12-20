import Sun524.Bilateral
import Sun524.RegSum

/-! # Normalizing the bilateral sum at zero

The two halves share the same regularized kernel. On the positive half, the
substitution `m = k + 1/2 + t` shifts the leading power sum by less than one
index. The pole coefficient therefore agrees with that of the Riemann zeta
function. On the negative half an additional factor of `t^4` forces the limit
to vanish.
-/

noncomputable section
open Filter Real Set Asymptotics
open scoped Topology

namespace Sun524

private theorem right_id : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

private theorem small_positive : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (1/16) :=
  eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num))

private theorem zeta_residue :
    Tendsto (fun t => t * shiftedZeta t) (𝓝[>] (0 : ℝ)) (𝓝 (1/4)) := by
  have h := (right_id.mul ((shiftedZeta_bound.trans_tendsto right_id).add_const
    eulerMascheroniConstant)).add_const (1/4)
  rw [zero_mul, zero_add] at h
  refine h.congr' ?_
  filter_upwards [small_positive] with t ht
  have hp := ht.1
  field_simp
  ring

private theorem Vneg_zero :
    Tendsto (fun t => ∑' k, Vneg t k) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hc : ContinuousAt (fun t => 2*π^2 / Gamma (1-t)^4) 0 := by
    have hg : ContinuousAt (fun t => Gamma (1-t)) 0 := by
      apply ContinuousAt.comp (g := Gamma) (f := fun t => 1-t)
      · exact (smooth_gamma (by norm_num)).continuousAt
      · fun_prop
    exact continuousAt_const.div (hg.pow 4) (by simp)
  have hm := ((hc.tendsto.mono_left nhdsWithin_le_nhds).mul zeta_residue).add
    (right_id.mul (regSum_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
  have h := ((right_id.pow 4).const_mul (-16)).mul hm
  rw [zero_pow (by decide : 4 ≠ 0), mul_zero, zero_mul] at h
  refine h.congr' ?_
  filter_upwards [small_positive] with t ht
  have hs := regTerm_summable_near (t := t) ⟨by linarith [ht.1], ht.2⟩
  rw [Vneg_sum, mSum_split ht.1 hs]
  ring

private def idx (k : ℕ) (t : ℝ) : ℝ := (k:ℝ)+1+1/2+t

private def mainTerm (t : ℝ) (k : ℕ) : ℝ := (idx k t)^(-1-4*t)

private def errorTerm (t : ℝ) (k : ℕ) : ℝ := regKernel (idx k t) t

private theorem idx_bounds (k : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 (1/16)) :
    (k:ℝ)+1 ≤ idx k t ∧ idx k t ≤ (k:ℝ)+1+1 := by
  unfold idx
  constructor <;> linarith [ht.1, ht.2]

private theorem V_positive_eq (k : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 (1/16)) :
    V t (k+1) = 32 * Gamma (1+t)^4 / π^2 * t * (mainTerm t k + errorTerm t k) := by
  have hp : 0 < t := ht.1
  have hm : 1 ≤ idx k t := (show 1 ≤ (k:ℝ)+1 by simp).trans (idx_bounds k ht).1
  rw [mainTerm, errorTerm, regKernel, mul_sub, mul_one, add_sub_cancel,
    kernel_product (idx k t) t hm ht.2]
  rw [V, b, poch_gamma _ (by norm_num : (0:ℝ) < 1/2),
    poch_gamma _ (by positivity : 0 < 1+t), Gamma_one_half_eq, Nat.cast_succ,
    show idx k t - t = 1/2 + ((k:ℝ)+1) by unfold idx; ring,
    show idx k t + 1/2 = 1+t+((k:ℝ)+1) by unfold idx; ring,
    div_div_div_comm, div_pow, div_pow (Real.sqrt π),
    show (Real.sqrt π)^4 = π^2 by rw [show 4 = 2*2 by rfl, pow_mul, sq_sqrt pi_pos.le]]
  unfold idx
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

private theorem mainTerm_bounds {t : ℝ} (ht : t ∈ Ioo 0 (1/16)) (k : ℕ) :
    1 / (↑(k+1 : ℕ)+1 : ℝ)^(1+4*t) ≤ mainTerm t k ∧
    mainTerm t k ≤ 1 / ((k:ℝ)+1)^(1+4*t) := by
  have hp := ht.1
  have h := idx_bounds k ht
  have hx : 0 < idx k t := lt_of_lt_of_le (by positivity) h.1
  rw [mainTerm, show -1-4*t = -(1+4*t) by ring, Real.rpow_neg hx.le, ← one_div, Nat.cast_succ]
  exact ⟨one_div_le_one_div_of_le (by positivity)
    (rpow_le_rpow hx.le h.2 (by positivity)), one_div_le_one_div_of_le (by positivity)
    (rpow_le_rpow (by positivity) h.1 (by positivity))⟩

private theorem mainTerm_summable {t : ℝ} (ht : t ∈ Ioo 0 (1/16)) : Summable (mainTerm t) :=
  .of_nonneg_of_le (fun k => le_trans (by positivity) (mainTerm_bounds ht k).1)
    (fun k => (mainTerm_bounds ht k).2) (shiftedZeta_summable ht.1)

private theorem mainTerm_limit :
    Tendsto (fun t => t * ∑' k, mainTerm t k) (𝓝[>] (0 : ℝ)) (𝓝 (1/4)) := by
  have hl := zeta_residue.sub right_id
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl zeta_residue ?_ ?_
  · filter_upwards [small_positive] with t ht
    have hs := shiftedZeta_summable ht.1
    rw [shiftedZeta, hs.tsum_eq_zero_add, Nat.cast_zero, zero_add, one_rpow, div_one]
    rw [mul_add, mul_one, add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left (((summable_nat_add_iff 1).mpr hs).tsum_le_tsum
      (fun k => (mainTerm_bounds ht k).1) (mainTerm_summable ht)) ht.1.le
  · filter_upwards [small_positive] with t ht
    exact mul_le_mul_of_nonneg_left ((mainTerm_summable ht).tsum_le_tsum
      (fun k => (mainTerm_bounds ht k).2) (shiftedZeta_summable ht.1)) ht.1.le

private theorem errorTerm_bound :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ t ∈ Ioo (0 : ℝ) (1/16),
      ∀ k, ‖errorTerm t k‖ ≤ u k := by
  obtain ⟨u, hu, h⟩ := regKernel_uniform
  exact ⟨u, hu, fun t ht k => h k _ (idx_bounds k ht).1 t ⟨by linarith [ht.1], ht.2⟩⟩

private theorem errorTerm_limit :
    Tendsto (fun t => t * ∑' k, errorTerm t k) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨u, hu, h⟩ := errorTerm_bound
  refine IsBigO.trans_tendsto (IsBigO.of_bound (∑' k, u k) ?_) right_id
  filter_upwards [small_positive] with t ht
  have hs : Summable (errorTerm t) := .of_norm_bounded hu (h t ht)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum (h t ht) hu)) (norm_nonneg _)

private theorem Y_zero : Tendsto Y (𝓝[>] (0 : ℝ)) (𝓝 (8/π^2)) := by
  have hc : ContinuousAt (fun t => 32*Gamma (1+t)^4/π^2) 0 := by
    have hg : ContinuousAt (fun t => Gamma (1+t)) 0 := by
      apply ContinuousAt.comp (g := Gamma) (f := fun t => 1+t)
      · exact (smooth_gamma (by norm_num)).continuousAt
      · fun_prop
    exact (continuousAt_const.mul (hg.pow 4)).div_const _
  have h₀ : Tendsto (fun t : ℝ => 8*t*(2*t+1)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Continuous (fun t : ℝ => 8*t*(2*t+1)) by fun_prop).tendsto 0
      |>.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  have h := h₀.add ((hc.tendsto.mono_left nhdsWithin_le_nhds).mul
    (mainTerm_limit.add errorTerm_limit))
  rw [add_zero, Gamma_one, one_pow, mul_one, add_zero, zero_add,
    show 32/π^2*(1/4) = 8/π^2 by ring] at h
  refine h.congr' ?_
  filter_upwards [small_positive] with t ht
  obtain ⟨u, hu, he⟩ := errorTerm_bound
  have hs : Summable (errorTerm t) := .of_norm_bounded hu (he t ht)
  rw [Y, (V_summable t ht.1).tsum_eq_zero_add]
  simp_rw [V_positive_eq _ ht, tsum_mul_left, (mainTerm_summable ht).tsum_add hs]
  simp only [V, b, poch, Finset.range_zero, Finset.prod_empty, div_one, one_pow,
    Nat.cast_zero, mul_zero, zero_add, mul_one]
  ring

theorem bilateral_zero :
    Tendsto (fun t : ℝ => A t * (Y t + ∑' k : ℕ, Vneg t k))
      (𝓝[>] 0) (𝓝 (8/Real.pi^2)) := by
  simpa only [A_zero, add_zero, one_mul] using
    (A_deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul (Y_zero.add Vneg_zero)

end Sun524

import Sun518.FluxDefs
import Sun518.TopEdge
import Sun518.Measure

/-!
# Errors at the upper edges of the rectangle

At the turning point of `p` we subtract the unshifted edge before integration.
The factor `1 - p` then supplies the extra inverse power of the index.
-/

open Filter Topology Set Finset Real intervalIntegral

namespace Sun518

theorem errR_int (s t H : ℝ) (hH : 64 ≤ H) (N : ℕ) :
    IntervalIntegrable (fun h => errR s t h N) MeasureTheory.volume 64 H :=
  top_integrable s t H hH N

theorem errP_int (s t H : ℝ) (hH : 64 ≤ H) (N : ℕ) :
    IntervalIntegrable (fun h => errP s t h N) MeasureTheory.volume 64 H := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hH]
  intro h hh
  have hm := (M_deriv h hh.1).continuousAt
  have hs := weight_sum_continuousAt (r_pos h hh.1) (r_deriv h hh.1).continuousAt s N
  have hw := weight_continuousAt (p_pos h hh.1) (p_deriv h hh.1).continuousAt
  exact ((((lp_cont h hh.1).mul hm).mul hs).mul
    ((continuousAt_const.mul (hw t N)).sub (continuousAt_const.mul (hw 0 N)))).continuousWithinAt

private theorem mesh_squeeze {f : ℕ × ℝ → ℝ} {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (hf : ∀ N : ℕ, 1 ≤ N → ∀ H : ℝ, 512 ≤ H → |f (N,H)| ≤ b N) : Tendsto f mesh (𝓝 0) := by
  have hfst : Tendsto Prod.fst mesh atTop := tendsto_fst.mono_left curry_le_prod
  refine squeeze_zero_norm' ?_ (hb.comp hfst)
  rw [mesh, eventually_curry_iff]
  filter_upwards [eventually_ge_atTop 1] with N hN
  filter_upwards [eventually_ge_atTop 512] with H hH
  rw [norm_eq_abs]
  exact hf N hN H hH

theorem errR_limit (s t : ℝ) (hs : 0 < s) (ht : 0 ≤ t) (_ht' : t ≤ 1) :
    Tendsto (fun z : ℕ × ℝ => ∫ h in (64:ℝ)..z.2, errR s t h z.1) mesh (𝓝 0) :=
  mesh_squeeze (top_bound_tendsto s) fun N hN H hH => top_int s t hs.le ht H hH N hN

theorem fN_le_two (s : ℝ) (hs : 0 ≤ s) (h : ℝ) (hh : 64 ≤ h) (N : ℕ) :
    fN s (r h) N ≤ 2 := by
  refine le_trans (sum_le_sum ?_) (sum_geometric_two_le N)
  intro n _
  exact (weight_le_pow hs (r_pos h hh) ((r_le_u h hh).trans (by norm_num [u])) n).trans
    (pow_le_pow_left₀ (r_pos h hh).le ((r_le_u h hh).trans (by norm_num [u])) n)

private theorem weighted_term (q t : ℝ) (hq : 0 < q) (ht : 0 ≤ t) (N : ℕ) :
    J t * ((N:ℝ)+t)^3 * w t q N = ((N:ℝ)+t)^3 * a (N+t) * q^t * q^N := by
  have hj := J_pos t ht
  rw [w, b, rpow_add hq, rpow_natCast]
  field_simp

private theorem weighted_gap (q t : ℝ) (hq : 0 < q) (hq' : q ≤ 1) (ht : 0 ≤ t)
    (ht' : t ≤ 1) (N : ℕ) (hN : 1 ≤ N) :
    |J t * ((N:ℝ)+t)^3 * w t q N - (N:ℝ)^3 * w 0 q N| ≤
      (7*(N:ℝ)^2 * a N + (N:ℝ)^3 * a N * (1-q)) * q^N := by
  have he := weighted_term q 0 hq le_rfl N
  simp [J] at he
  rw [weighted_term q t hq ht N, he, ← sub_mul, abs_mul, abs_of_nonneg (pow_nonneg hq.le N)]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hq.le _)
  have hN₁ : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hN₀ : (0:ℝ) < N := by linarith
  have ha := a_pos N hN₀.le
  have hb := a_pos ((N:ℝ)+t) (by positivity)
  obtain ⟨hl, hu⟩ := a_diff_bound N hN t ht ht'
  have hpow : q ≤ q^t := by
    simpa using rpow_le_rpow_of_exponent_ge hq hq' ht'
  have hpow' := rpow_le_one hq.le hq' ht
  have hgap := sub_nonneg.mpr hq'
  rw [abs_le]
  constructor
  · have h₁ : a N * q - 3/(N:ℝ)*a N ≤ a (N+t) * q^t := by
      apply le_trans _ (mul_le_mul_of_nonneg_right hl (rpow_pos_of_pos hq _).le)
      rw [sub_mul]
      exact sub_le_sub (mul_le_mul_of_nonneg_left hpow ha.le)
        (mul_le_of_le_one_right (by positivity) hpow')
    have h₂ := mul_le_mul_of_nonneg_left h₁ (pow_nonneg hN₀.le 3)
    rw [mul_sub, show (N:ℝ)^3 * (3/N*a N) = 3*(N:ℝ)^2*a N by field_simp] at h₂
    have h₃ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hN₀.le (le_add_of_nonneg_right ht) 3)
      (mul_nonneg hb.le (rpow_pos_of_pos hq t).le)
    linarith only [h₂, h₃, show 0 < (N:ℝ)^2*a N by positivity]
  · have h₁ : ((N:ℝ)+t)^3 ≤ (N:ℝ)^3 + 7*(N:ℝ)^2 := by
      apply le_trans (pow_le_pow_left₀ (by positivity) (add_le_add_left ht' (N:ℝ)) 3)
      nlinarith
    have h₂ := mul_le_of_le_one_right (by positivity : 0 ≤ ((N:ℝ)+t)^3 * a (N+t)) hpow'
    have h₃ := mul_le_mul h₁ hu hb.le (by positivity)
    linarith only [h₂, h₃, show 0 ≤ (N:ℝ)^3*a N*(1-q) by positivity]

theorem errP_bound (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (N : ℕ) (hN : 1 ≤ N) (H : ℝ) (hH : 512 ≤ H) :
    |∫ h in (64:ℝ)..H, errP s t h N| ≤ 64 * ((N:ℝ) * a N) := by
  have h₀ : (64:ℝ) ≤ H := by linarith
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N from hN)
  have ha := a_pos N hn.le
  have hf := (lp_integrable 64 H le_rfl h₀ N).const_mul (28 * (N:ℝ)^2 * a N)
  have hg := (lp_gap_integrable H h₀ N).const_mul (4 * (N:ℝ)^3 * a N)
  apply (abs_integral_le_integral_abs h₀).trans
  refine (integral_mono_on h₀ (errP_int s t H h₀ N).abs (hf.add hg) ?_).trans ?_
  · intro h hh
    have hr := r_pos h hh.1
    have hp := p_pos h hh.1
    have hm := M_pos h hh.1
    have hs₀ : 0 ≤ fN s (r h) N := sum_nonneg fun n _ => (weight_pos hs hr n).le
    rw [errP, abs_mul, abs_mul, abs_mul, abs_of_pos hm, abs_of_nonneg hs₀]
    have h₁ := mul_le_mul (M_le_two h hh.1) (fN_le_two s hs h hh.1 N) hs₀
      (by norm_num : (0:ℝ) ≤ 2)
    rw [mul_assoc |lp h|]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (abs_nonneg (lp h)))
      (weighted_gap _ t hp (p_le_one h hh.1) ht ht' N hN) (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  · rw [integral_add hf hg, integral_const_mul, integral_const_mul]
    have h₁ := mul_le_mul_of_nonneg_left (lp_int H hH N hN)
      (by positivity : 0 ≤ 28 * (N:ℝ)^2 * a N)
    have h₂ := mul_le_mul_of_nonneg_left (lp_int_gap H hH N hN)
      (by positivity : 0 ≤ 4 * (N:ℝ)^3 * a N)
    apply (add_le_add h₁ h₂).trans
    field_simp
    linarith

private theorem a_mul_index : Tendsto (fun n : ℕ => (n:ℝ) * a n) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs := (a_weight_limit 0 le_rfl).mul (hn.const_div_atTop 1).sqrt
  rw [sqrt_zero, mul_zero] at hs
  refine hs.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with n h
  rw [add_zero, one_div, sqrt_inv, ← div_eq_mul_inv]
  field_simp
  rw [sq_sqrt h.le, mul_comm]

theorem errP_limit (s t : ℝ) (hs : 0 < s) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Tendsto (fun z : ℕ × ℝ => ∫ h in (64:ℝ)..z.2, errP s t h z.1) mesh (𝓝 0) := by
  have hb := a_mul_index.const_mul 64
  rw [mul_zero] at hb
  exact mesh_squeeze hb (errP_bound s t hs.le ht ht')

end Sun518

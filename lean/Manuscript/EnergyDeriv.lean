import Manuscript.Energy
import Manuscript.Telescope
import Sun518.TopEdge
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! # The differentiated infinite triangle in Section 4

Take the derivative after finite telescoping, using a locally uniform
geometric majorant for each series and for the remaining boundary.
-/
noncomputable section
open Filter Topology Finset Set
namespace Sun518.MS

private theorem radial_majorant (t : ℝ) :
    Summable (fun n : ℕ => (1/2:ℝ)^n * Q (n+t)) := by
  have hs (k : ℕ) := summable_pow_mul_geometric_of_norm_lt_one k
    (r := (1/2:ℝ)) (by norm_num)
  refine ((((hs 3).mul_left 3192).add ((hs 2).mul_left (9576*t+1288))).add
    ((hs 1).mul_left (9576*t^2+2576*t+180)) |>.add ((hs 0).mul_left (Q t))).congr fun n => ?_
  unfold Q P
  ring

private def radialDom := {h : ℝ | r h * p h ∈ Ioo (0:ℝ) (1/2)}

private theorem radialDom_mem (h : ℝ) (hh : 64 ≤ h) : radialDom ∈ 𝓝 h := by
  have hr := r_pos h hh
  have hl := (mul_le_of_le_one_right hr.le (p_le_one h hh)).trans (r_le_u h hh)
  exact (((r_deriv h hh).continuousAt.mul (p_deriv h hh).continuousAt).tendsto)
    (Ioo_mem_nhds (mul_pos hr (p_pos h hh)) (hl.trans_lt (by norm_num [u])))

private theorem radial_bound (t : ℝ) (ht : 0 < t) (n : ℕ) (h : ℝ) (hh : h ∈ radialDom) :
    ‖radialTerm t h n‖ ≤ (1/2:ℝ)^n * Q (n+t) := by
  obtain ⟨hp,hh'⟩ := hh
  have hQ : 0 ≤ Q (n+t) := by unfold Q P; positivity
  have hb := b_pos t ht.le n
  rw [radialTerm, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ hQ
  refine (mul_le_of_le_one_left (Real.rpow_nonneg hp.le _)
    (pow_le_one₀ hb.le (b_le_one t ht.le n))).trans ?_
  refine (Real.rpow_le_rpow_of_exponent_ge hp (hh'.le.trans (by norm_num : (1/2:ℝ) ≤ 1))
    (le_add_of_nonneg_right ht.le)).trans ?_
  rw [Real.rpow_natCast]
  exact pow_le_pow_left₀ hp.le hh'.le _

theorem radial_cont (t : ℝ) (ht : 0 < t) (h : ℝ) (hh : 64 ≤ h) :
    ContinuousAt (radial t) h := by
  have hc : ContinuousOn (radial t) (radialDom ∩ Ioi 0) := by
    refine continuousOn_tsum (f := fun n y => radialTerm t y n) ?_ (radial_majorant t)
      (fun n y hy => radial_bound t ht n y hy.1)
    intro n y hy
    have hr : 0 < r y * p y := hy.1.1
    have hy' : 0 < y := hy.2
    have hq : ContinuousAt (fun z => r z * p z) y := by
      unfold r p
      fun_prop (disch := positivity)
    exact ((continuousAt_const.mul (hq.rpow_const (.inl hr.ne'))).mul
      continuousAt_const).continuousWithinAt
  exact hc.continuousAt (inter_mem (radialDom_mem h hh) (Ioi_mem_nhds (by linarith)))

private theorem tail_zero {s : Set ℝ} {h : ℝ} (hh : s ∈ 𝓝 h)
    {d : ℕ → ℝ} (hd : Summable d) {f : ℕ → ℝ → ℝ}
    (hf : ∀ n, ∀ x ∈ s, ‖f n x‖ ≤ d n) :
    Tendsto (fun z : ℕ × ℝ => (∑' n, f n z.2) - ∑ n ∈ range z.1, f n z.2)
      (atTop ×ˢ 𝓝 h) (𝓝 0) := by
  have hu := (tendstoUniformlyOn_tsum_nat hd hf).tendstoUniformlyOnFilter.mono_right
    (le_principal_iff.mpr hh)
  simpa only [Metric.tendsto_nhds, dist_zero_right, Metric.tendstoUniformlyOnFilter_iff,
    dist_eq_norm, sub_zero] using hu

private theorem w_bound (t : ℝ) (ht : 0 < t) (n : ℕ) (h : ℝ) (hh : h ∈ Ici (64:ℝ)) :
    ‖w t (r h) n‖ ≤ u^n := by
  rw [Real.norm_of_nonneg (weight_pos ht.le (r_pos h hh) n).le]
  exact (weight_le_pow ht.le (r_pos h hh)
    ((r_le_u h hh).trans (by norm_num [u])) n).trans
    (pow_le_pow_left₀ (r_pos h hh).le (r_le_u h hh) _)

private theorem boundary_zero (t : ℝ) (ht : 0 < t) (h : ℝ) (hh : 64 < h) :
    Tendsto (fun z : ℕ × ℝ => ((z.1:ℝ)+t)^3 * w t (r z.2) z.1 *
        (∑ n ∈ range z.1, w t (p z.2) n)) (atTop ×ˢ 𝓝 h) (𝓝 0) := by
  have hs (k : ℕ) := summable_pow_mul_geometric_of_norm_lt_one k (r := u) (by norm_num [u])
  have hs' : Summable (fun n : ℕ => ((n:ℝ)+t)^3 * u^n * n) := by
    refine ((((hs 4).add ((hs 3).mul_left (3*t))).add ((hs 2).mul_left (3*t^2))).add
      ((hs 1).mul_left (t^3))).congr (fun n => ?_)
    ring
  refine squeeze_zero_norm' ?_ (hs'.tendsto_atTop_zero.comp tendsto_fst)
  filter_upwards [tendsto_snd.eventually (Ici_mem_nhds hh)] with z hz
  have hp := p_pos z.2 hz
  have hsum := sum_nonneg (s := range z.1) (fun n _ => (weight_pos ht.le hp n).le)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg hsum,
    Real.norm_of_nonneg (by positivity : 0 ≤ ((z.1:ℝ)+t)^3)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (w_bound t ht z.1 z.2 hz) (by positivity))
    (weight_sum_le ht.le hp (p_le_one z.2 hz) z.1) hsum (by unfold u; positivity)

private def triD (t : ℝ) (N : ℕ) (h : ℝ) :=
  t^3 * Real.exp (t*L (p h)) * lp h * M h * (∑ m ∈ range N, w t (r h) m)
    - Up h / 375 * (∑ m ∈ range N, radialTerm t h m)
    - 4*lr h/M h * ((N:ℝ)+t)^3 * w t (r h) N * (∑ n ∈ range N, w t (p h) n)

private theorem triD_limit (t : ℝ) (ht : 0 < t) (h : ℝ) (hh : 64 < h) :
    TendstoUniformlyOnFilter (triD t)
      (fun y => t^3 * Real.exp (t*L (p y)) * lp y * M y * F t (r y) -
        Up y / 375 * radial t y) atTop (𝓝 h) := by
  have hf := tail_zero (Ici_mem_nhds hh)
    (summable_geometric_of_lt_one (by norm_num [u] : 0 ≤ u) (by norm_num [u]))
    (f := fun n y => w t (r y) n) (w_bound t ht)
  have hg := tail_zero (radialDom_mem h hh.le) (radial_majorant t)
    (f := fun n y => radialTerm t y n) (radial_bound t ht)
  have hc := (M_deriv h hh.le).continuousAt
  have hp := p_pos h hh.le
  have hM := M_pos h hh.le
  have h' : 0 < h := by linarith
  have hA : ContinuousAt (fun y => t^3 * Real.exp (t*L (p y)) * lp y * M y) h :=
    ((continuousAt_const.mul (continuousAt_const.mul
      (((p_deriv h hh.le).continuousAt.div_const 1728).log (by positivity))).rexp).mul
        (lp_cont h hh.le)).mul hc
  have hB : ContinuousAt (fun y => Up y / 375) h := by
    unfold Up
    fun_prop (disch := positivity)
  have hC : ContinuousAt (fun y => 4*lr y / M y) h :=
    (continuousAt_const.mul (lr_cont h hh.le)).div hc hM.ne'
  have hz := (((hA.tendsto.comp tendsto_snd).mul hf).sub
    ((hB.tendsto.comp tendsto_snd).mul hg)).add
    ((hC.tendsto.comp tendsto_snd).mul (boundary_zero t ht h hh))
  simp only [mul_zero, sub_zero, add_zero] at hz
  refine Metric.tendstoUniformlyOnFilter_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.mp hz ε hε] with z hz'
  rw [dist_zero_right] at hz'
  rw [dist_eq_norm]
  refine lt_of_eq_of_lt (congrArg norm ?_) hz'
  simp only [Function.comp_apply, triD, radial, F]
  ring

/-- The identity holds throughout the open interval, including `p 512 = 1`. -/
theorem energy_deriv (t : ℝ) (ht : 0 < t) (h : ℝ) (hh : 64 < h) :
    HasDerivAt (energy t) (t^3 * Real.exp (t*L (p h)) * lp h * M h * F t (r h) -
      Up h / 375 * radial t h) h := by
  refine hasDerivAt_of_tendstoUniformlyOnFilter (f := fun N y => tri t y N)
    (triD_limit t ht h hh) ?_ ?_
  · filter_upwards [tendsto_snd.eventually (Ici_mem_nhds hh)] with z hz using
      triangle_deriv ht hz z.1
  · filter_upwards [Ici_mem_nhds hh] with y hy using energy_limit t ht y hy

end Sun518.MS

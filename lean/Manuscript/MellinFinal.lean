import Manuscript.MellinAsymptotic
import Manuscript.MellinGreen
import Manuscript.LogDelta
import Manuscript.JetDecay
import Manuscript.PullPhi
import Sun524.RealStirling

/-!
# Evaluation of the Mellin transform by periodicity

The beta asymptotic and Stirling's formula give a limit at positive infinity.
The recurrence transports that limit to every positive argument. The pole at
zero then determines its value without computing the endpoint coefficient.
-/

open Filter Topology Real Asymptotics
namespace Sun518.MS

/- The following three auxiliary proofs reproduce the real-variable
Stirling calculation in `Sun518.Measure`, using the normalized gamma
estimates of `Sun524.RealStirling` and `Sun524.KLimit`. -/
private theorem a_duplication (x : ℝ) (hx : 0 < x) :
    a x = Gamma (3*x+1/2) / (3^(3*x) * √π * Gamma (x+1)^3) := by
  have h := Gamma_mul_Gamma_add_half (3*x+1/2)
  rw [show 3*x+1/2+1/2 = 3*x+1 by ring, show 2*(3*x+1/2) = 6*x+1 by ring,
    show 1-(6*x+1) = -(6*x) by ring, rpow_neg (by norm_num)] at h
  have hp : (1728:ℝ)^x = 2^(6*x) * 3^(3*x) := by
    rw [rpow_mul (by norm_num : (0:ℝ) ≤ 2), rpow_mul (by norm_num : (0:ℝ) ≤ 3),
      ← mul_rpow (by positivity) (by positivity)]
    norm_num
  unfold a
  rw [hp]
  field_simp at h ⊢
  exact h.symm

private theorem a_weight (x : ℝ) (hx : 0 < x) :
    (√x)^3 * a x =
      Sun524.weight (3*x) / (Sun524.weight x ^ 3 * √π) *
        (√x * Gamma (x+1/2) / Gamma (x+1))^3 := by
  have he : exp (3*x * log (3*x) - 3*x) = 3^(3*x) * exp (x * log x - x)^3 := by
    rw [log_mul (by norm_num) hx.ne', rpow_def_of_pos (by norm_num),
      ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    norm_num
    ring
  rw [a_duplication x hx, Sun524.weight, Sun524.weight, he]
  field_simp

private theorem a_weight_top :
    Tendsto (fun x : ℝ => (√x)^3 * a x) atTop (𝓝 (1/(2*π*√π))) := by
  have h₁ := Sun524.weight_limit_top
  have h₃ := h₁.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 3))
  have h := (h₃.div ((h₁.pow 3).mul_const (√π)) (by positivity)).mul
    (Sun524.gamma_half_limit.pow 3)
  rw [one_pow, mul_one, pow_succ, sq_sqrt (by positivity)] at h
  have hC : √(2*π) / (2*π * √(2*π) * √π) = 1/(2*π*√π) := by field_simp
  rw [hC] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  exact (a_weight x hx).symm

theorem a_stirling :
    Tendsto (fun t : ℝ => t^(3/2:ℝ) * a t) atTop (𝓝 (1/(2*π*√π))) := by
  refine a_weight_top.congr' ((eventually_gt_atTop 0).mono fun t ht => ?_)
  rw [sqrt_eq_rpow, ← rpow_mul_natCast ht.le, show 1/2 * (↑(3:ℕ) : ℝ) = 3/2 by norm_num]

private theorem scaled_limit :
    Tendsto (fun t : ℝ => t^(3/2:ℝ) * I delta t) atTop (𝓝 (deltaCoefficient * Gamma (3/2))) := by
  have he := (isBigO_refl (fun t : ℝ => t^(3/2:ℝ)) atTop).mul mellin_asymptotic
  have hz := he.trans_tendsto ((tendsto_rpow_neg_atTop zero_lt_one).congr'
    ((eventually_gt_atTop 0).mono fun t ht => by
      simp only [← rpow_add ht, show 3/2 + -(5/2:ℝ) = -1 by norm_num]))

  have h := hz.add (beta_three_half_limit.const_mul deltaCoefficient)
  rw [zero_add] at h
  exact h.congr fun t => by ring

private theorem normalized_limit :
    ∃ C : ℝ, Tendsto (fun t => normFactor t * I delta t) atTop (𝓝 C) := by
  refine ⟨_, (a_stirling.mul scaled_limit).congr' ((eventually_gt_atTop 0).mono fun t ht => ?_)⟩
  rw [mul_mul_mul_comm, ← rpow_add ht, show 3/2 + (3/2:ℝ) = ↑(3:ℕ) by norm_num,
    rpow_natCast, ← mul_assoc]
  rfl

/-- Evaluation of the Mellin transform in Section 7. -/
theorem mellin (t : ℝ) (ht : 0 < t) : I delta t = 1/(2*π^2*t^3*a t) := by
  obtain ⟨C, hC⟩ := normalized_limit
  have hrec := mellin_recurrence (@delta_hom) jet_decay delta_integrable
  have hconst (s : ℝ) (hs : 0 < s) : normFactor s * I delta s = C :=
    tendsto_nhds_unique tendsto_const_nhds
      ((hC.comp (tendsto_atTop_add_const_right atTop s tendsto_natCast_atTop_atTop)).congr
        (mellin_periodic delta hrec s hs))
  have hz : Tendsto (fun _ : ℝ => C) (𝓝[>] 0) (𝓝 (1/(2*π^2)*1)) :=
    (delta_zero.mul a_limit_zero).congr' (Eventually.mono self_mem_nhdsWithin
      fun s hs => (mul_right_comm _ _ _).trans (hconst s hs))
  have he := (hconst t ht).trans (tendsto_nhds_unique tendsto_const_nhds hz)
  rw [mul_assoc (2*π^2), ← div_div, eq_div_iff (mul_pos (pow_pos ht _) (a_pos t ht.le)).ne',
    mul_comm, ← normFactor, he, mul_one]

end Sun518.MS

import Manuscript.Branches
import Manuscript.Cauchy
import Manuscript.Quad
import Manuscript.UniformGeom
import Manuscript.Identify
import Manuscript.LogDefs

/-! # A uniform third-order remainder on both sides of the turning point -/
noncomputable section
open Filter Set Topology Asymptotics Real
namespace Sun518.MS

/-- Take the Cauchy radius to 1/8 from below. -/
theorem cauchy_quad (f : ℂ → ℂ) (g : ℝ → ℝ) (K : ℝ)
    (hK : 0 < K)
    (hd : ∀ z : ℂ, ‖z‖ < 1/8 → DifferentiableAt ℂ f z)
    (hb : ∀ z : ℂ, ‖z‖ < 1/8 → ‖f z‖ ≤ K)
    (he : ∀ t : ℝ, 0 < t → t < 1/8 → (f t).re = g t)
    (a b c : ℝ) (htay : (fun t => g t - (a+t*b+t^2*c)) =O[𝓝[>] (0:ℝ)] (fun t => t^3))
    (t : ℝ) (ht : 0 < t) (ht' : t < 1/16) :
    |g t - (a+t*b+t^2*c)| ≤ K * (8*t)^3 / (1-8*t) := by
  have hR : Tendsto (fun R => R) (𝓝[<] (1/8:ℝ)) (𝓝 (1/8)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h := (tendsto_const_nhds (x := t)).div hR (by norm_num : (1/8:ℝ) ≠ 0)
  have hl := ((h.pow 3).const_mul K).div (h.const_sub 1) (by linarith : 1-t/(1/8) ≠ 0)
  rw [show t/(1/8) = 8*t by ring] at hl
  apply ge_of_tendsto hl
  filter_upwards [Ioo_mem_nhdsLT (show t < 1/8 by linarith)] with R hRt
  obtain ⟨A,B,C,habc,hbound⟩ := cauchy_coeffs f g R K hK (ht.trans hRt.1) hRt.2 hd hb he
  obtain ⟨rfl,rfl,rfl⟩ := match_quad a b c A B C g htay habc
  exact hbound t ht hRt.1

theorem cubic_bound {x t K : ℝ} (hK : 0 < K) (ht : 0 < t) (ht' : t < 1/16)
    (hx : |x| ≤ K * (8*t)^3 / (1-8*t)) : |x| ≤ 1024*K*t^3 :=
  hx.trans ((div_le_iff₀ (by linarith)).mpr (by
    linarith [mul_lt_mul_of_pos_left ht' (by positivity : 0 < 8192*K*t^3)]))

theorem uniform_first : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t < 1/16 →
    ∀ h : ℝ, 64 ≤ h → h ≤ 512 → |M h * F t (r h) - X t (p h)| ≤ C*t^3 := by
  obtain ⟨K,hK,hb⟩ := low_bound
  refine ⟨1024*K,by positivity,fun t ht ht' h hh hu => ?_⟩
  have hr := r_pos h hh
  have hr' : r h < 1 := (r_le_u h hh).trans_lt (by norm_num [u])
  have he (s : ℝ) (hs : 0 < s) (hs' : s < 1/8) : ((M h:ℂ)*Fc s (r h)).re = M h * F s (r h) :=
    by simp [Fc_real _ _ hs hs' hr hr']
  have hx := ((fixed_from_series _ hr hr').const_mul_left (M h)).congr_left (g := fun t => t^3)
    (f₂ := fun t => M h*F t (r h) - (M h*phi 0 (r h) + t*(M h*phi 1 (r h)) + t^2*(M h*phi 2 (r h))))
    (fun _ => by ring)
  have hb' := cauchy_quad (fun z => (M h:ℂ) * Fc z (r h)) (fun s => M h * F s (r h))
    K hK (fun z hz => (Fc_diff z hz _ hr hr').const_mul _) (hb h hh hu) he _ _ _ hx t ht ht'
  exact le_trans (le_of_eq (congrArg abs (by rw [← XY_lower t h hh hu]; ring))) (cubic_bound hK ht ht' hb')

private theorem exp_piece (h : ℝ) (s : ℝ) (hs : 0 < s) (hs' : s < 1/8)
    (hr : 0 < r h) (hr' : r h < 1) :
    ((M h:ℂ) * Fc s (r h) - Complex.exp (2*(s:ℂ)*L (p h))).re =
      M h * F s (r h) - Real.exp (s*(2*L (p h))) := by
  rw [Fc_real s _ hs hs' hr hr', show 2*(s:ℂ)*L (p h) = ((s*(2*L (p h)):ℝ) : ℂ) by push_cast; ring]
  rw [← Complex.ofReal_exp]
  simp only [Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem uniform_second : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t < 1/16 →
    ∀ h : ℝ, 512 ≤ h →
      |M h * F t (r h) - Y t (p h) - correction t (p h)| ≤ C*t^3*√(p h) := by
  obtain ⟨K,hK,hb⟩ := high_bound
  refine ⟨1024*K, by positivity, fun t ht ht' h hh => ?_⟩
  have h64 : 64 ≤ h := by linarith
  have hr := r_pos h h64
  have hp := p_pos h h64
  have hr' : r h < 1 := (r_le_u h h64).trans_lt (by norm_num [u])
  have hf := ((fixed_from_series _ hr hr').const_mul_left (M h)).sub (exp_quad (2*L (p h)))
  have hx := hf.congr_left
    (f₂ := fun s => M h*F s (r h) - Real.exp (s*(2*L (p h))) -
      (M h*phi 0 (r h) - 1 + s*(M h*phi 1 (r h)-2*L (p h)) +
        s^2*(M h*phi 2 (r h)-2*(L (p h))^2))) (fun _ => by ring)
  have hd (z : ℂ) (hz : ‖z‖ < 1/8) :
      DifferentiableAt ℂ (fun w => (M h:ℂ)*Fc w (r h) - Complex.exp (2*w*L (p h))) z :=
    ((Fc_diff z hz _ hr hr').const_mul _).sub (by fun_prop)
  have hK' : 0 < K*(p h)^(3/4:ℝ) := by positivity
  have htay := cubic_bound hK' ht ht' (cauchy_quad _ _ _ hK' hd (hb h hh)
    (fun s hs hs' => exp_piece h s hs hs' hr hr') _ _ _ hx t ht ht')
  have hpow : (p h)^(3/4:ℝ) ≤ √(p h) :=
    by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge hp (p_le_one h h64) (by norm_num)
  refine le_trans (le_of_eq (congrArg abs ?_)) (htay.trans ?_)
  · rw [← XY_upper t h hh, correction, show 2*t*L (p h) = t*(2*L (p h)) by ring]
    ring
  exact (le_of_eq (by ring : 1024*(K*p h^(3/4:ℝ))*t^3 = 1024*K*t^3*p h^(3/4:ℝ))).trans
    (mul_le_mul_of_nonneg_left hpow (by positivity))

end Sun518.MS

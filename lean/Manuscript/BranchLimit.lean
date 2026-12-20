import Sun518.Geometry

/-! # The relative scale of the two parameters at infinity -/

open Filter Topology Asymptotics Real
namespace Sun518.MS

theorem inv_le_p (h : ℝ) (hh : 512 ≤ h) : 1/h ≤ p h := by
  have hp : 0 < h := by linarith
  unfold p
  rw [div_le_div_iff₀ hp (by positivity), one_mul]
  calc
    _ ≤ (2*h)^3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    _ ≤ _ := by nlinarith [pow_nonneg hp.le 3]

theorem M_sub_one_bound (h : ℝ) (hh : 512 ≤ h) : ‖M h - 1‖ ≤ 120*p h := by
  have h₀ : 64 ≤ h := by linarith
  have hp : 0 < h := by linarith
  rw [norm_of_nonneg (sub_nonneg.mpr (one_le_M h h₀))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (inv_le_p h hh) (by norm_num : (0:ℝ) ≤ 120))
  have ha : M h ^ 2 - 1 ≤ 240 * (1/h) := by
    rw [M_sq h h₀]
    field_simp
    nlinarith
  nlinarith [sq_nonneg (M h - 1)]

theorem M_sub_one_isBigO : (fun h => M h - 1) =O[atTop] p := by
  apply IsBigO.of_bound 120
  filter_upwards [eventually_ge_atTop 512] with h hh
  rw [norm_of_nonneg (p_pos h (by linarith)).le]
  exact M_sub_one_bound h hh

private theorem log_inc (h c : ℝ) (hh : 0 < h) (hc : 0 ≤ c) :
    0 ≤ log (h+c)-log h ∧ log (h+c)-log h ≤ c*(1/h) := by
  rw [← log_div (by positivity) hh.ne']
  exact ⟨log_nonneg ((one_le_div hh).mpr (by linarith)),
    (log_le_sub_one_of_pos (by positivity)).trans_eq (by field_simp; ring)⟩

theorem Lr_sub_bound (h : ℝ) (hh : 512 ≤ h) : ‖L (r h) - 2*L (p h)‖ ≤ 1536*p h := by
  have hp : 0 < h := by linarith
  rw [norm_eq_abs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (inv_le_p h hh) (by norm_num : (0:ℝ) ≤ 1536))
  have ha := log_inc h 16 hp (by norm_num)
  have hb := log_inc h 256 hp (by norm_num)
  unfold L r p
  rw [show 1728*h/(h+16)^3/1728 = h/(h+16)^3 by ring,
    show 1728*h^2/(h+256)^3/1728 = h^2/(h+256)^3 by ring,
    log_div hp.ne' (by positivity), log_div (by positivity) (by positivity),
    log_pow, log_pow, log_pow, abs_le]
  push_cast
  constructor <;> linarith [show 0 < 1/h by positivity]

theorem Lr_sub_isBigO : (fun h => L (r h) - 2*L (p h)) =O[atTop] p := by
  apply IsBigO.of_bound 1536
  filter_upwards [eventually_ge_atTop 512] with h hh
  rw [norm_of_nonneg (p_pos h (by linarith)).le]
  exact Lr_sub_bound h hh

theorem r_top_right : Tendsto r atTop (𝓝[>] (0:ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_r
    ((eventually_ge_atTop 64).mono fun h hh => r_pos h hh)

theorem p_top_right : Tendsto p atTop (𝓝[>] (0:ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_p
    ((eventually_ge_atTop 64).mono fun h hh => p_pos h hh)

theorem log_ratio_limit :
    Tendsto (fun h => log (r h) / log (p h)) atTop (𝓝 2) := by
  have he := (Lr_sub_isBigO.trans_tendsto tendsto_p).sub_const (log 1728)
  have hp := Real.tendsto_log_nhdsGT_zero.comp p_top_right
  have hz := ((he.mul hp.inv_tendsto_atBot).const_add 2)
  rw [mul_zero, add_zero] at hz
  refine hz.congr' ((eventually_gt_atTop 512).mono ?_)
  intro h hh
  have h₀ : 64 ≤ h := by linarith
  have hn := (Real.log_neg (p_pos h h₀) (p_lt_one h h₀ hh.ne')).ne
  dsimp only [Pi.inv_apply, Function.comp_apply]
  rw [L, L, log_div (r_pos h h₀).ne' (by norm_num),
    log_div (p_pos h h₀).ne' (by norm_num)]
  field_simp
  ring

end Sun518.MS

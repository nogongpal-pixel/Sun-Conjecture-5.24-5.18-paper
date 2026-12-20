import Manuscript.BranchLimit
import Manuscript.ComplexShift
import Sun518.Bracket

/-! # Bounds on a fixed complex disk for the two branches

Above the turning point, remove the common exponential first. The
remaining expression has a factor of `p`, while the exponential costs at
most `p^(-1/4)`. On the bounded branch the parameter `r` stays away from
zero.
-/

open Complex
namespace Sun518.MS

private theorem exp_L_bound (z : ℂ) (hz : ‖z‖ ≤ 1/4) (q : ℝ)
    (hq : 0 < q) (hq' : q ≤ 1) :
    ‖exp (z * L q)‖ ≤ Real.exp (Real.log 1728 / 4) * q^(-(1/4):ℝ) := by
  have hl : L q ≤ 0 := Real.log_nonpos (by positivity)
    ((div_le_one (by norm_num : (0:ℝ) < 1728)).mpr (by linarith))
  have hr : -(1/4:ℝ) ≤ z.re := by linarith [(abs_le.mp (abs_re_le_norm z)).1]
  rw [norm_exp, re_mul_ofReal, Real.rpow_def_of_pos hq, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  refine (mul_le_mul_of_nonpos_right hr hl).trans_eq ?_
  rw [L, Real.log_div hq.ne' (by norm_num)]
  ring

private theorem r_le_p (h : ℝ) (hh : 512 ≤ h) : r h ≤ p h := by
  have hp : 0 < h := by linarith
  unfold r p
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hi : (h+256)^3 ≤ h*(h+16)^3 := by
    calc
      _ ≤ (2*(h+16))^3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 1728*h)).trans_eq (by ring)

private theorem separate_factor (h : ℝ) (z : ℂ) :
    (M h:ℂ) * Fc z (r h) - exp (2*z*L (p h)) =
      exp (2*z*L (p h)) * ((-1:ℂ) +
        exp (z * ↑(L (r h)-2*L (p h))) * ↑(M h) * T z (r h)) := by
  have he : exp (2*z*L (p h)) * exp (z * ↑(L (r h)-2*L (p h))) =
      exp (z*L (r h)) := by
    rw [← exp_add, ofReal_sub, ofReal_mul, ofReal_ofNat]
    congr 1
    ring
  rw [Fc, ← he]
  ring

theorem high_bound : ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 512 ≤ h →
    ∀ z : ℂ, ‖z‖ < 1/8 →
      ‖(M h:ℂ) * Fc z (r h) - exp (2*z*L (p h))‖ ≤ C * (p h)^(3/4:ℝ) := by
  obtain ⟨C, hc, hb⟩ := bracket_bound 1536 2 (by norm_num) (by norm_num)
  refine ⟨Real.exp (Real.log 1728 / 4)*C, by positivity, fun h hh z hz => ?_⟩
  have hl : 64 ≤ h := by linarith
  have hp := p_pos h hl
  have hr := r_pos h hl
  have h₁ : |M h + -1| ≤ 1536/(1/p h) := by
    have hM := M_sub_one_bound h hh
    rw [Real.norm_eq_abs] at hM
    rw [← sub_eq_add_neg, div_div_eq_mul_div, div_one]
    linarith
  have h₂ : r h ≤ 1536/(1/p h) := by
    rw [div_div_eq_mul_div, div_one]
    linarith [r_le_p h hh]
  have hw : ‖z * ↑(L (r h) - 2*L (p h))‖ ≤ 1536/(1/p h) := by
    rw [div_div_eq_mul_div, div_one]
    rw [norm_mul, norm_real]
    exact (mul_le_mul hz.le (Lr_sub_bound h hh) (norm_nonneg _) (by norm_num)).trans
      (by linarith)
  have ht := hb (1/p h) (-1) (M h) (r h) _ _
    ((one_le_div hp).mpr (p_le_one h hl)) (by norm_num) h₁ hr.le h₂ hw
    (T_bound z hz _ hr (r_le_u h hl))
  rw [ofReal_neg, ofReal_one, div_div_eq_mul_div, div_one] at ht
  have he := exp_L_bound (2*z) (by rw [norm_mul]; norm_num; linarith) _ hp (p_le_one h hl)
  rw [separate_factor]
  refine (norm_mul_le_of_le he ht).trans_eq ?_
  rw [show (3/4:ℝ) = -(1/4)+1 by norm_num, Real.rpow_add_one hp.ne']
  ring

theorem low_bound : ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 64 ≤ h → h ≤ 512 →
    ∀ z : ℂ, ‖z‖ < 1/8 → ‖(M h:ℂ) * Fc z (r h)‖ ≤ C := by
  refine ⟨2 * (Real.exp (Real.log 1728 / 4) * (r 512)^(-(1/4):ℝ) * 3),
    by have := r_pos 512 (by norm_num); positivity, fun h hh hu z hz => ?_⟩
  have hr := r_pos h hh
  have hu₁ : r h ≤ 1 := (r_le_u h hh).trans (by norm_num [u])
  have ht : ‖T z (r h)‖ ≤ 3 := by
    have h₀ := norm_sub_le (T z (r h) - 1) (-1)
    simp only [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_one] at h₀
    linarith [T_bound z hz _ hr (r_le_u h hh)]
  have he := exp_L_bound z (by linarith) _ hr hu₁
  have hm : ‖(M h:ℂ)‖ ≤ 2 := by
    rw [norm_real, Real.norm_of_nonneg (M_pos h hh).le]
    exact M_le_two h hh
  have hle := strictAntiOn_r.antitoneOn hh (show (512:ℝ) ∈ Set.Ici 64 by norm_num) hu
  rw [Fc]
  refine norm_mul_le_of_le hm (norm_mul_le_of_le (he.trans ?_) ht)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (r_pos 512 (by norm_num)) hle (by norm_num)) (by positivity)

end Sun518.MS

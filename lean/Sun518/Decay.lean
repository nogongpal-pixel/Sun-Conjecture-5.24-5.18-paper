import Sun518.Geometry

/-! # Uniform bounds for the endpoint correction

Use the shifted variable `h-63`, whose range starts at one. The logarithmic
differences are controlled by `log (1+x) ≤ x`; the rational estimates and
the bound on `M-1` hold on the entire half-line.
-/

open Real
namespace Sun518

private theorem log_shift_bound (h c : ℝ) (hh : 64 ≤ h) (hc : 0 ≤ c) :
    0 ≤ log (h+c) - log (h-63) ∧ log (h+c) - log (h-63) ≤ (c+63)/(h-63) := by
  have hy : 0 < h-63 := by linarith
  have hp : 0 < h := by linarith
  rw [← log_div (by positivity) hy.ne']
  exact ⟨log_nonneg ((one_le_div hy).mpr (by linarith)),
    (log_le_sub_one_of_pos (by positivity)).trans_eq (by field_simp; ring)⟩

private theorem log_decay (h : ℝ) (hh : 64 ≤ h) :
    |L (r h)+2*log (h-63)| ≤ 1728/(h-63) ∧
    |L (p h)+log (h-63)| ≤ 1728/(h-63) := by
  have hy : 0 < h-63 := by linarith
  have hp : 0 < h := by linarith
  have h₀ := log_shift_bound h 0 hh le_rfl
  have h₁ := log_shift_bound h 16 hh (by norm_num)
  have h₂ := log_shift_bound h 256 hh (by norm_num)
  rw [add_zero] at h₀
  unfold L r p
  rw [show 1728*h/(h+16)^3/1728 = h/(h+16)^3 by ring,
    show 1728*h^2/(h+256)^3/1728 = h^2/(h+256)^3 by ring,
    log_div hp.ne' (by positivity), log_div (by positivity) (by positivity),
    log_pow, log_pow, log_pow, abs_le, abs_le]
  push_cast
  simp only [div_eq_mul_inv] at *
  have hi : 0 < (h-63)⁻¹ := by positivity
  constructor <;> constructor <;> linarith

private theorem M_decay (h : ℝ) (hh : 64 ≤ h) : M h - 1 ≤ 120/(h-63) := by
  have hy : 0 < h-63 := by linarith
  have hp : 0 < h := by linarith
  have he : M h ^ 2 - 1 = 240 / (h+16) := by
    rw [M_sq h hh]
    field_simp
    ring
  have hl : 240 / (h+16) ≤ 2 * (120 / (h-63)) := by field_simp; linarith
  nlinarith [sq_nonneg (M h-1)]

private theorem lp_decay (h : ℝ) (hh : 64 ≤ h) :
    |(h-63)*lp h*M h+1| ≤ 1728/(h-63) := by
  have hy : 0 < h-63 := by linarith
  have hp : 0 < h := by linarith
  have h₀ : 0 ≤ (h-63)*lp h+1 := by
    unfold lp
    field_simp
    nlinarith
  have h₁ : (h-63)*lp h+1 ≤ 831/(h-63) := by
    unfold lp
    field_simp
    nlinarith
  have hl := mul_nonneg h₀ (M_pos h hh).le
  have hu := mul_le_mul h₁ (M_le_two h hh) (M_pos h hh).le (by positivity)
  have hm := M_decay h hh
  have hm' := one_le_M h hh
  rw [abs_le]
  simp only [div_eq_mul_inv] at *
  have hi : 0 < (h-63)⁻¹ := by positivity
  constructor <;> linarith

private theorem lr_decay (h : ℝ) (hh : 64 ≤ h) :
    |(h-63)*(4*lr h/M h)+8| ≤ 1728/(h-63) := by
  have hy : 0 < h-63 := by linarith
  have hp : 0 < h := by linarith
  have h₀ : 0 ≤ (h-63)*(4*lr h)+8 := by
    unfold lr
    field_simp
    nlinarith
  have h₁ : (h-63)*(4*lr h)+8 ≤ 696/(h-63) := by
    unfold lr
    field_simp
    nlinarith
  have hm := M_decay h hh
  have hm' := one_le_M h hh
  rw [show (h-63)*(4*lr h/M h)+8 = ((h-63)*(4*lr h)+8*M h)/M h by
    have := M_pos h hh
    field_simp]
  have ha : 0 ≤ (h-63)*(4*lr h)+8*M h := by linarith
  rw [abs_of_nonneg (div_nonneg ha (M_pos h hh).le)]
  refine (div_le_self ha hm').trans ?_
  simp only [div_eq_mul_inv] at *
  have hi : 0 < (h-63)⁻¹ := by positivity
  linarith

theorem decay_bounds : ∃ K : ℝ, 0 < K ∧ ∀ h : ℝ, 64 ≤ h →
    |L (r h)+2*Real.log (h-63)| ≤ K/(h-63) ∧
    |L (p h)+Real.log (h-63)| ≤ K/(h-63) ∧
    |(h-63)*lp h*M h+1| ≤ K/(h-63) ∧
    |(h-63)*(4*lr h/M h)+8| ≤ K/(h-63) ∧
    r h ≤ K/(h-63) ∧ p h ≤ K/(h-63) := by
  refine ⟨1728, by norm_num, fun h hh => ?_⟩
  have hy : 0 < h-63 := by linarith
  have hp : 0 < h := by linarith
  have hl := log_decay h hh
  refine ⟨hl.1, hl.2, lp_decay h hh, lr_decay h hh, ?_, ?_⟩
  · unfold r
    field_simp
    nlinarith [pow_nonneg hp.le 3]
  · unfold p
    field_simp
    nlinarith

end Sun518

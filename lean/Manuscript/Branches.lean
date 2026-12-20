import Manuscript.UpperLimit
import Manuscript.UpperODE

/-! # The two branch formulas of Section 5 -/

open Real
namespace Sun518.MS

/-- The third-order pullback and its limiting condition on the open branch. -/
theorem phi_upper_open (j : ℕ) (hj : j ≤ 2) (h : ℝ) (hh : 512 < h) :
    M h * phi j (r h) = 2^j * phi j (p h) :=
  upper_from_limit j hj (upper_asym_limit j hj) h hh

theorem branch_upper (h : ℝ) (hh : 512 < h) :
    √(M h) * G (r h) = G (p h) ∧ √(M h) * Z (r h) = 2 * Z (p h) :=
  positive_of_upper phi_upper_open h hh

theorem branch_lower (h : ℝ) (hh : 64 ≤ h) (hu : h ≤ 512) :
    √(M h) * G (r h) = Z (p h) ∧ √(M h) * Z (r h) = 2 * G (p h) :=
  continue_upper phi_upper_open h hh hu

theorem branch_upper_closed (h : ℝ) (hh : 512 ≤ h) :
    √(M h) * G (r h) = G (p h) ∧ √(M h) * Z (r h) = 2 * Z (p h) :=
  (Branch.continuation branch_upper).1 h hh

theorem ratio_upper (h : ℝ) (hh : 512 < h) :
    Z (r h) / G (r h) = 2 * Z (p h) / G (p h) := by
  obtain ⟨hg,hz⟩ := branch_upper h hh
  rw [← hz, ← hg, mul_div_mul_left _ _ (sqrt_pos.mpr (M_pos h (by linarith))).ne']

theorem phi_lower (h : ℝ) (hh : 64 ≤ h) (hu : h ≤ 512) :
    M h * phi 0 (r h) = phi 2 (p h)/(2*π^2) ∧
    M h * phi 1 (r h) = 2 * phi 1 (p h) ∧
    M h * phi 2 (r h) = 8*π^2 * phi 0 (p h) :=
  lower_from_upper phi_upper_open h hh hu

theorem phi_upper (j : ℕ) (hj : j ≤ 2) (h : ℝ) (hh : 512 ≤ h) :
    M h * phi j (r h) = 2^j * phi j (p h) := by
  rcases hh.eq_or_lt with rfl | ht
  · have he : G (p 512) = Z (p 512) := by
      rw [p512, G, Z, show 1 - v 1 = v 1 by norm_num [v]]
    obtain ⟨e₀,e₁,e₂⟩ := phi_lower 512 (by norm_num) le_rfl
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · rw [e₀, pow_zero, one_mul]
      simp only [phi, he]
      field_simp
    · simpa only [pow_one] using e₁
    · rw [e₂]
      simp only [phi, he]
      ring
  exact phi_upper_open j hj h ht

theorem XY_lower (t h : ℝ) (hh : 64 ≤ h) (hu : h ≤ 512) :
    M h * (phi 0 (r h) + t*phi 1 (r h) + t^2*phi 2 (r h)) = X t (p h) := by
  obtain ⟨e₀,e₁,e₂⟩ := phi_lower h hh hu
  unfold X
  linear_combination e₀ + t*e₁ + t^2*e₂

theorem XY_upper (t h : ℝ) (hh : 512 ≤ h) :
    M h * (phi 0 (r h) + t*phi 1 (r h) + t^2*phi 2 (r h)) = Y t (p h) := by
  have H := fun j hj => phi_upper j hj h hh
  unfold Y
  linear_combination H 0 (by norm_num) + t * H 1 (by norm_num) + t^2 * H 2 le_rfl

end Sun518.MS

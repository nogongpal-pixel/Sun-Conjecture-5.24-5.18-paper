import Sun518.Endpoints
import Sun518.TopEdge
import Manuscript.EnergyDefs

/-! # Uniform majorants for the summands in the triangle

Scale the two numerators jointly in the reciprocal parameter and the two
exponents. The scaled polynomials are bounded on a fixed compact cube. -/

noncomputable section
open Set Filter Topology
namespace Sun518.MS

private def scaledR (z a b c : ℝ) : ℝ :=
    4 * (1-8*z)^2 * (1+64*z) * (1+256*z)^2 * a^2
  - 2 * (1-512*z) * (1-8*z) * (1+64*z) * (1+16*z) * (1+256*z) * (a*b)
  + (1-512*z)^2 * (1+64*z) * (1+16*z)^2 * b^2
  + 48 * z * (5 + 208*z - 20992*z^2) * (1+256*z) * (a*c)
  - 24 * z * (41 - 1664*z - 163840*z^2) * (1+16*z) * (b*c)
  - 120 * z * (1+64*z) * (1 - 88*z + 4096*z^2) * c^2

private def scaledK (z a c : ℝ) : ℝ :=
    -8 * (5 + 1736*z + 956416*z^2 + 2621440*z^3) * a^2
  + 288 * z * (43 - 4352*z) * (a*c) + 144 * z * (13 - 512*z) * c^2


private theorem compact_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ z a b c : ℝ, z ∈ Icc (0:ℝ) 1 → a ∈ Icc (0:ℝ) 1 →
      b ∈ Icc (0:ℝ) 1 → c ∈ Icc (0:ℝ) 1 →
      ‖scaledR z a b c‖ ≤ C ∧ ‖scaledK z a c‖ ≤ C := by
  let K := Icc (0:ℝ) 1
  have hK : IsCompact (K ×ˢ K ×ˢ K ×ˢ K) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  let f := fun x : ℝ × ℝ × ℝ × ℝ =>
    ‖scaledR x.1 x.2.1 x.2.2.1 x.2.2.2‖ + ‖scaledK x.1 x.2.1 x.2.2.2‖
  have hc : Continuous f := by unfold f scaledR scaledK; fun_prop
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|B|+1, by positivity, fun z a b c hz ha hb hc => ?_⟩
  have h := hB (z,a,b,c) ⟨hz,ha,hb,hc⟩
  simp only [f, Real.norm_eq_abs] at h
  have hh := (le_abs_self _).trans h
  simp only [Real.norm_eq_abs]
  constructor <;> linarith [abs_nonneg (scaledR z a b c), abs_nonneg (scaledK z a c), le_abs_self B]

private theorem restore_bound {h N D s X C : ℝ} (hh : 64 ≤ h)
    (hs : 0 < s) (hX : 0 < X) (hD : s ≤ D) (hN : ‖N / (s*X^2)‖ ≤ C) :
    ‖M h * N / D‖ ≤ (2*C)*X^2 := by
  have hN' : ‖N‖ ≤ C*(s*X^2) := by
    simpa only [norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ s*X^2),
      div_le_iff₀ (by positivity : 0 < s*X^2)] using hN
  have hd := hs.trans_le hD
  rw [norm_div, norm_mul, Real.norm_of_nonneg (M_pos h hh).le, Real.norm_of_nonneg hd.le]
  refine (div_le_div_of_nonneg_left (mul_nonneg (M_pos h hh).le (norm_nonneg _)) hs hD).trans ?_
  rw [div_le_iff₀ hs]
  refine (mul_le_mul (M_le_two h hh) hN' (norm_nonneg _) (by norm_num)).trans_eq ?_
  ring

set_option maxHeartbeats 1300000 in
/-- Uniform quadratic bounds including the turning point. -/
theorem energy_kernel_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ h x y X : ℝ, 64 ≤ h → 0 ≤ y → y ≤ x → x ≤ X → 1 ≤ X →
      ‖R h x y‖ ≤ C*X^2 ∧ ‖kDiag h x‖ ≤ C*X^2 := by
  obtain ⟨C,hC,h⟩ := compact_bound
  refine ⟨2*C, by positivity, fun z x y X hz hy hyx hx hX => ?_⟩
  have hz' : 0 < z := by linarith
  have hX' : 0 < X := by linarith
  have hx' := hy.trans hyx
  have ht := h (1/z) (x/X) (y/X) (1/X)
    ⟨by positivity, (div_le_one hz').mpr (by linarith)⟩
    ⟨by positivity, (div_le_one hX').mpr hx⟩
    ⟨by positivity, (div_le_one hX').mpr (hyx.trans hx)⟩
    ⟨by positivity, (div_le_one hX').mpr hX⟩
  constructor
  · apply restore_bound hz (by positivity : 0 < z^5) hX'
    · rw [show z^5 = z^2*z^3 by ring]
      exact mul_le_mul (pow_le_pow_left₀ hz'.le (by linarith) 2)
        (pow_le_pow_left₀ hz'.le (by linarith) 3) (by positivity) (by positivity)
    convert ht.1 using 2
    unfold Rnum scaledR
    field_simp
  · apply restore_bound hz (by positivity : 0 < z^3) hX'
    · exact (pow_le_pow_left₀ hz'.le (by linarith : z ≤ z+256) 3).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num))
    convert ht.2 using 2
    unfold kNum scaledK
    field_simp

end Sun518.MS

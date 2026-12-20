import Sun524.ComplexBilateralDefs
import Sun524.Bilateral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! # Bounds and regularity on the right half-plane in Section 5 -/

noncomputable section
namespace Sun524
open Complex Filter MeasureTheory

theorem Ac_real (t : ℝ) : Ac t = (A t : ℂ) := by
  simp [Ac, A, ← Gamma_ofReal, ofReal_cpow (by norm_num : (0:ℝ) ≤ 4)]

theorem vp_real (t : ℝ) (k : ℕ) : vp t k = (V t k : ℂ) := by
  simp [vp, V, b, pochC, poch, ofReal_prod]

theorem vn_real (t : ℝ) (k : ℕ) : vn t k = (Vneg t k : ℂ) := by
  simp [vn, Vneg, pochC, poch, ofReal_prod]

theorem bilateral_real (t : ℝ) :
    bilateral t = ((A t * (Y t + ∑' k : ℕ, Vneg t k) : ℝ) : ℂ) := by
  simp only [bilateral, Ac_real, vp_real, vn_real, Y, ofReal_mul, ofReal_add, ofReal_tsum]

private theorem pochC_nonzero {z : ℂ} (hz : 0 < z.re) (k : ℕ) : pochC z k ≠ 0 := by
  unfold pochC
  refine Finset.prod_ne_zero_iff.mpr fun j _ => ne_zero_of_re_pos ?_
  rw [add_re, natCast_re]
  positivity

theorem Ac_diff (z : ℂ) (hz : 0 < z.re) : DifferentiableAt ℂ Ac z := by
  have hd : (↑(Real.sqrt Real.pi) : ℂ) * Gamma (1+z) ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.mpr (by positivity))
      (Gamma_ne_zero_of_re_pos (by simp; linarith))
  unfold Ac
  fun_prop (disch := first | exact hd | exact Or.inl (by norm_num) |
    intro n hn
    have h := congrArg Complex.re hn
    simp at h
    linarith [Nat.cast_nonneg (α := ℝ) n])

theorem vp_diff (k : ℕ) (z : ℂ) (hz : 0 < z.re) :
    DifferentiableAt ℂ (fun w => vp w k) z := by
  have hd : pochC (1+z) k ≠ 0 := pochC_nonzero (by simp; linarith) k
  unfold vp pochC
  fun_prop (disch := exact hd)

theorem vn_diff (k : ℕ) (z : ℂ) (_hz : 0 < z.re) :
    DifferentiableAt ℂ (fun w => vn w k) z := by
  have hd : pochC (1/2) (k+1) ≠ 0 := pochC_nonzero (by norm_num) _
  unfold vn pochC
  fun_prop (disch := exact hd)

private theorem vp_ratio (a : ℝ) (ha : 0 < a) (k : ℕ) (z : ℂ) (hz : a ≤ z.re) :
    ‖(pochC (1/2) k / pochC (1+z) k)^4‖ ≤ b a k := by
  have hu : 0 < poch (1/2) k := Finset.prod_pos (fun i _ => by positivity)
  have hv : 0 < poch (1+a) k := Finset.prod_pos (fun i _ => by positivity)
  have hd : poch (1+a) k ≤ ‖pochC (1+z) k‖ := by
    unfold pochC poch
    rw [norm_prod]
    refine Finset.prod_le_prod (fun i _ => by positivity) ?_
    intro i _
    refine le_trans ?_ (re_le_norm _)
    simp only [add_re, natCast_re, one_re]
    linarith
  have hn : pochC (1/2) k = ((poch (1/2) k : ℝ) : ℂ) := by
    simp [pochC, poch, ofReal_prod]
  rw [norm_pow, norm_div, hn, Complex.norm_of_nonneg hu.le]
  exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hu.le hv hd) 4

/-- A fixed convergent positive row dominates the full nonnegative half of
the bilateral sum on a vertical strip, up to a quadratic factor. -/
theorem vp_bound (a : ℝ) (ha : 0 < a) (_ha' : a < 1) :
    ∃ (M : ℕ → ℝ) (N : ℕ), Summable M ∧ ∀ (k : ℕ) (z : ℂ), a ≤ z.re → z.re ≤ 3 →
      ‖vp z k‖ ≤ M k * (1+|z.im|)^N * Real.exp (2*Real.pi*|z.im|) := by
  refine ⟨fun k => 21/a * V a k, 2, (V_summable a ha).mul_left _, ?_⟩
  intro k z h₁ h₂
  have hz : ‖z‖ ≤ 3*(1+|z.im|) := by
    refine (norm_le_abs_re_add_abs_im z).trans ?_
    rw [abs_of_pos (ha.trans_le h₁)]
    linarith [abs_nonneg z.im]
  have hp : ‖4*(k:ℂ)+2*z+1‖ ≤ 7*(1+|z.im|)*(4*k+2*a+1) := by
    calc
      _ ≤ ‖4*(k:ℂ)‖ + ‖2*z‖ + ‖(1:ℂ)‖ :=
        (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
      _ = 4*k + 2*‖z‖ + 1 := by simp
      _ ≤ _ := by
        nlinarith [abs_nonneg z.im, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (abs_nonneg z.im),
          mul_nonneg ha.le (abs_nonneg z.im), Nat.cast_nonneg (α := ℝ) k]
  have hb : 0 ≤ b a k := by unfold b; positivity
  have hv : 0 ≤ V a k := by unfold V; positivity
  apply le_trans _ (le_mul_of_one_le_right (by positivity)
    (Real.one_le_exp (by positivity : 0 ≤ 2*Real.pi*|z.im|)))
  unfold vp
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
  calc
    _ ≤ 8 * (3*(1+|z.im|)) * (7*(1+|z.im|)*(4*k+2*a+1)) * b a k := by
      gcongr
      exact vp_ratio a ha k z h₁
    _ = _ := by unfold V; field_simp; ring

private theorem Ac_beta (z : ℂ) (hz : 1 ≤ z.re) :
    Gamma (z+1/2) / ((Real.sqrt Real.pi:ℂ) * Gamma (1+z)) =
      betaIntegral (1/2) (z+1/2) / (Real.pi:ℂ) := by
  have hp : (Real.sqrt Real.pi:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hg : Gamma (1/2) = (Real.sqrt Real.pi:ℂ) := by
    rw [← Real.Gamma_one_half_eq, ← Gamma_ofReal]
    norm_num
  have hsq : (Real.pi : ℂ) = (Real.sqrt Real.pi : ℂ)^2 := by
    rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  rw [betaIntegral_eq_Gamma_mul_div _ _ (by norm_num) (by simp; linarith), hg,
    show 1/2+(z+1/2) = 1+z by ring, hsq, div_div]
  conv_lhs => rw [← mul_div_mul_left _ _ hp]
  congr 1
  ring1

/-- The beta integral has the integrable majorant `x ↦ x ^ (-1/2)`, uniformly
when the real part of the shift is at least one. -/
theorem Ac_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 → ‖Ac z‖ ≤ C := by
  let f (x : ℝ) := (x:ℂ)^((1:ℂ)/2-1)
  let B := ∫ x in (0:ℝ)..1, ‖f x‖
  have hi : IntervalIntegrable f volume 0 1 := by
    simpa [f] using betaIntegral_convergent (u := 1/2) (v := 1) (by norm_num) (by norm_num)
  have hB : 0 ≤ B := intervalIntegral.integral_nonneg (by norm_num) (fun x _ => norm_nonneg _)
  refine ⟨(B / Real.pi)^5 + 1, by positivity, ?_⟩
  intro z hz _
  have hβ : ‖betaIntegral (1/2) (z+1/2)‖ ≤ B := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ hi.norm
    refine Eventually.of_forall fun x hx => ?_
    have h : 0 < (z+1/2-1).re := by simp; linarith
    rw [norm_mul, show (1:ℂ)-x = ((1-x:ℝ):ℂ) by push_cast; rfl,
      norm_cpow_eq_rpow_re_of_nonneg (sub_nonneg.mpr hx.2) h.ne']
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one (sub_nonneg.mpr hx.2)
      (sub_le_self _ hx.1.le) h.le)
  have hpow : ‖(4:ℂ)^(-z)‖ ≤ 1 := by
    rw [show (4:ℂ) = ((4:ℝ):ℂ) by norm_num, norm_cpow_eq_rpow_re_of_pos (by norm_num), neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  unfold Ac
  rw [Ac_beta z hz, norm_mul, norm_pow, norm_div, Complex.norm_of_nonneg Real.pi_pos.le]
  refine le_trans (mul_le_of_le_one_left (by positivity) hpow) ?_
  exact le_trans (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hβ Real.pi_pos.le) 5)
    (le_add_of_nonneg_right zero_le_one)

end Sun524

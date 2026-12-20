import Sun518.CoeffBound
import Sun518.FluxDefs
import Sun518.Decay
import Sun518.Front
import Sun518.Bracket

/-! # A common majorant for the two regularized boundary integrands

Write each integrand as a common power of `h-63` times a difference
vanishing at infinity. The two differences share the same logarithmic
correction, while the normalized finite series start with constant term one.
-/

noncomputable section
namespace Sun518

open Complex

private def dN (z : ℂ) (q : ℝ) (N : ℕ) :=
  exp (z * Real.log 1728) * ∑ n ∈ Finset.range N, bC z n * (q:ℂ)^n

private def front (z : ℂ) (t h : ℝ) :=
  exp (-(2*z+t)*Real.log (h-63)) / ↑(h-63:ℝ)

private def correction (z : ℂ) (t h : ℝ) :=
  z * ↑(L (r h)+2*Real.log (h-63)) + (t:ℂ) * ↑(L (p h)+Real.log (h-63))

def fiC (z : ℂ) (t h : ℝ) (N : ℕ) :=
  front z t h * (1 + exp (correction z t h) * ↑((h-63)*lp h*M h) * dN z (r h) N)

def fcC (z : ℂ) (t h : ℝ) (N : ℕ) :=
  front z t h * (8 + exp (correction z t h) * ↑((h-63)*(4*lr h/M h)) * dN t (p h) N)

private theorem dN_real (s q : ℝ) (N : ℕ) (hs : 0 ≤ s) (hq : 0 < q) :
    exp ((s:ℂ) * L q) * dN s q N = (fN s q N : ℂ) := by
  rw [dN, ← mul_assoc, ← exp_add, fN, ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← mul_add, ← ofReal_add, L, Real.log_div hq.ne' (by norm_num), sub_add_cancel,
    bC_real s (by linarith), w, Real.rpow_add hq, Real.rpow_natCast, Real.rpow_def_of_pos hq]
  rw [mul_comm (Real.log q), ofReal_mul, ofReal_mul, ofReal_pow, ofReal_exp, ofReal_mul]
  ring

private theorem front_real (s t h : ℝ) : front s t h = (base s t h : ℂ) := by
  simp [front, base]

private theorem front_corr (z : ℂ) (t h : ℝ) (hh : 64 ≤ h) :
    front z t h * exp (correction z t h) * ↑(h-63:ℝ) =
      exp (z * L (r h)) * exp ((t:ℂ) * L (p h)) := by
  rw [front, div_mul_eq_mul_div, div_mul_cancel₀ _
    (ofReal_ne_zero.mpr (by linarith : h-63 ≠ 0)), ← exp_add, ← exp_add]
  congr 1
  simp only [correction, ofReal_add, ofReal_mul, ofReal_ofNat]
  ring

theorem fiC_real (s t h : ℝ) (N : ℕ) (hs : 0 ≤ s) (_hs' : s < 1/16)
    (_ht : 0 ≤ t) (_ht' : t < 1/16) (hh : 64 ≤ h) (_hN : 1 ≤ N) :
    fiC s t h N = (fi s t h N : ℂ) := by
  simp only [fiC, fi, ofReal_add, ofReal_mul, ofReal_exp, ← front_real,
    ← dN_real s _ N hs (r_pos h hh)]
  linear_combination (↑(lp h) * ↑(M h) * dN s (r h) N) * front_corr s t h hh

theorem fcC_real (s t h : ℝ) (N : ℕ) (_hs : 0 ≤ s) (_hs' : s < 1/16)
    (ht : 0 ≤ t) (_ht' : t < 1/16) (hh : 64 ≤ h) (_hN : 1 ≤ N) :
    fcC s t h N = (fc s t h N : ℂ) := by
  simp only [fcC, fc, ofReal_add, ofReal_ofNat, ofReal_mul, ofReal_exp, ← front_real,
    ← dN_real t _ N ht (p_pos h hh)]
  linear_combination (↑(4*lr h/M h) * dN t (p h) N) * front_corr s t h hh

private theorem dN_diff (z : ℂ) (q : ℝ) (N : ℕ) (hz : ‖z‖ < 1/16) :
    DifferentiableAt ℂ (fun y => dN y q N) z := by
  unfold dN
  exact DifferentiableAt.mul (by fun_prop)
    (DifferentiableAt.fun_sum fun n _ => (bC_diff n z hz).mul_const _)

private theorem fiC_diff (z : ℂ) (t h : ℝ) (N : ℕ) (hz : ‖z‖ < 1/16) :
    DifferentiableAt ℂ (fun y => fiC y t h N) z := by
  have hd := dN_diff z (r h) N hz
  unfold fiC front correction
  fun_prop

private theorem dN_zero_factor (z : ℂ) (hz : ‖z‖ < 1/16) :
    exp (z * Real.log 1728) * bC z 0 = 1 := by
  rw [bC_zero z hz, cpow_def_of_ne_zero (by norm_num), ← exp_add]
  rw [ofReal_log (by norm_num), ofReal_ofNat, mul_neg, mul_comm z, add_neg_cancel, exp_zero]

private theorem dN_bound : ∃ D : ℝ, 0 < D ∧
    ∀ (z : ℂ) (q : ℝ) (N : ℕ), ‖z‖ < 1/16 → 0 ≤ q → q ≤ 1 → 1 ≤ N →
      ‖dN z q N - 1‖ ≤ D * q := by
  obtain ⟨d, hd, hb⟩ := bC_bound
  have hn (n : ℕ) : 0 ≤ d (n+1) := (norm_nonneg _).trans (hb (n+1) 0 (by norm_num))
  refine ⟨1728 * ((∑' n : ℕ, d (n+1)) + 1),
    mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (tsum_nonneg hn) one_pos),
    fun z q N hz hq hq' hN => ?_⟩
  have he : ‖exp (z * Real.log 1728)‖ ≤ 1728 := by
    rw [norm_exp, re_mul_ofReal]
    exact (Real.exp_le_exp.mpr (mul_le_of_le_one_left
      (Real.log_nonneg (by norm_num)) (by linarith [re_le_norm z]))).trans_eq
      (Real.exp_log (by norm_num))
  obtain _ | N := N
  · omega
  rw [dN, Finset.sum_range_succ', pow_zero, mul_one, mul_add, dN_zero_factor z hz,
    add_sub_cancel_right, mul_assoc (1728:ℝ)]
  refine norm_mul_le_of_le he ((norm_sum_le_of_le _
    (n := fun n => d (n+1) * q) ?_).trans ?_)
  · exact fun n _ => norm_mul_le_of_le (hb (n+1) z hz) (by
      rw [norm_pow, norm_real, Real.norm_of_nonneg hq, pow_succ]
      exact mul_le_of_le_one_left hq (pow_le_one₀ hq hq'))
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (((summable_nat_add_iff 1).2 hd).sum_le_tsum _
    (fun n _ => hn n) |>.trans (le_add_of_nonneg_right zero_le_one)) hq

private theorem correction_bound (z : ℂ) (t h R : ℝ) (hz : ‖z‖ < 1/16)
    (ht : 0 ≤ t) (ht' : t < 1/16)
    (hr : |L (r h)+2*Real.log (h-63)| ≤ R) (hp : |L (p h)+Real.log (h-63)| ≤ R) :
    ‖correction z t h‖ ≤ R := by
  have h₁ (x : ℝ) (hx : |x| ≤ R) : ‖(x:ℂ)‖ ≤ R := by simpa [Real.norm_eq_abs] using hx
  have h₂ : ‖(t:ℂ)‖ ≤ 1/16 := by simpa [Real.norm_of_nonneg ht] using ht'.le
  exact (norm_add_le_of_le (norm_mul_le_of_le hz.le (h₁ _ hr))
    (norm_mul_le_of_le h₂ (h₁ _ hp))).trans (by linarith [(abs_nonneg _).trans hr])

private theorem flux_bound : ∃ K : ℝ, 0 < K ∧
    ∀ (t h : ℝ) (N : ℕ), 0 ≤ t → t < 1/16 → 64 ≤ h → 1 ≤ N →
      ∀ z : ℂ, ‖z‖ < 1/16 →
        ‖fiC z t h N‖ ≤ K * (h-63)^(-(3/2):ℝ) ∧
        ‖fcC z t h N‖ ≤ K * (h-63)^(-(3/2):ℝ) := by
  obtain ⟨K, hK, hdec⟩ := decay_bounds
  obtain ⟨D, hD, hd⟩ := dN_bound
  obtain ⟨C, hC, hb⟩ := bracket_bound K D hK hD
  refine ⟨C, hC, fun t h N ht ht' hh hN z hz => ?_⟩
  obtain ⟨hr, hp, hi, hc, hr', hp'⟩ := hdec h hh
  have hx : 1 ≤ h-63 := by linarith
  have hw := correction_bound z t h _ hz ht ht' hr hp
  have hf (v : ℂ) (hv : ‖v‖ ≤ C / (h-63)) :
      ‖front z t h * v‖ ≤ C * (h-63)^(-(3/2):ℝ) := by
    refine (norm_mul_le_of_le le_rfl hv).trans ?_
    exact le_trans (le_of_eq (by rw [front]; ring))
      (mul_le_mul_of_nonneg_left (front_bound z t _ hz ht hx) hC.le)
  refine ⟨hf _ ?_, hf _ ?_⟩
  · simpa only [ofReal_one] using hb _ 1 _ _ _ _ hx (by norm_num) hi (r_pos h hh).le hr' hw
      (hd z _ N hz (r_pos h hh).le ((r_le_u h hh).trans (by norm_num [u])) hN)
  · simpa only [ofReal_ofNat] using hb _ 8 _ _ _ _ hx (by norm_num) hc (p_pos h hh).le hp' hw
      (hd t _ N (by simpa [Real.norm_of_nonneg ht] using ht') (p_pos h hh).le (p_le_one h hh) hN)

theorem fiC_bound : ∃ K : ℝ, 0 < K ∧
    ∀ (t h : ℝ) (N : ℕ), 0 ≤ t → t < 1/16 → 64 ≤ h → 1 ≤ N →
      ∀ z : ℂ, ‖z‖ < 1/16 →
        DifferentiableAt ℂ (fun y => fiC y t h N) z ∧
        ‖fiC z t h N‖ ≤ K * (h-63)^(-(3/2):ℝ) :=
  let ⟨K, hK, hb⟩ := flux_bound
  ⟨K, hK, fun t h N ht ht' hh hN z hz =>
    ⟨fiC_diff _ _ _ _ hz, (hb t h N ht ht' hh hN z hz).1⟩⟩

theorem fcC_bound : ∃ K : ℝ, 0 < K ∧
    ∀ (t h : ℝ) (N : ℕ), 0 ≤ t → t < 1/16 → 64 ≤ h → 1 ≤ N →
      ∀ z : ℂ, ‖z‖ < 1/16 →
        DifferentiableAt ℂ (fun y => fcC y t h N) z ∧
        ‖fcC z t h N‖ ≤ K * (h-63)^(-(3/2):ℝ) :=
  let ⟨K, hK, hb⟩ := flux_bound
  ⟨K, hK, fun t h N ht ht' hh hN z hz =>
    ⟨by unfold fcC front correction; fun_prop, (hb t h N ht ht' hh hN z hz).2⟩⟩

end Sun518

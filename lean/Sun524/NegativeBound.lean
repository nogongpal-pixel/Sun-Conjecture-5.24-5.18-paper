import Sun524.ComplexBilateralDefs
import Sun524.PochLimit
import Sun524.EulerBound
import Mathlib.Analysis.PSeries

/-!
# Negative-index bounds for the bilateral sum

On a strip with real part at most three we separate the first four factors.
For the remaining product each real part is at least one. Euler's product
controls the dependence on the imaginary part, while the real rising
factorials give a summable sequence in the index.
-/

noncomputable section
namespace Sun524
open Filter Topology Finset Real Asymptotics

private def factorSq (z : ℂ) (j : ℕ) : ℝ :=
  ‖(-z + j) / ((1/2:ℂ) + j)‖^2

private theorem factorSq_eq (z : ℂ) (j : ℕ) :
    factorSq z j = (((j:ℝ)-z.re)^2 + z.im^2) / (1/2+j)^2 := by
  rw [factorSq, norm_div, div_pow, Complex.sq_norm, Complex.sq_norm]
  norm_num [Complex.normSq_apply]
  ring

private theorem first_factor (z : ℂ) (hz : 0 ≤ z.re) (hz' : z.re ≤ 3)
    (j : ℕ) (hj : j < 4) : factorSq z j ≤ (8 * (1+|z.im|))^2 := by
  have hj' : (j:ℝ) ≤ 3 := by exact_mod_cast (show j ≤ 3 by omega)
  have hj₀ : 0 ≤ (j:ℝ) := by positivity
  have hd : 1/4 ≤ (1/2+(j:ℝ))^2 := by nlinarith
  have hr : ((j:ℝ)-z.re)^2 ≤ 9 := by
    have h : |(j:ℝ)-z.re| ≤ 3 := abs_le.mpr (by constructor <;> linarith)
    exact (sq_le_sq.mpr (by simpa using h : |(j:ℝ)-z.re| ≤ |(3:ℝ)|)).trans (by norm_num)
  rw [factorSq_eq, div_le_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (sq_nonneg _))
  nlinarith [abs_nonneg z.im, sq_abs z.im, sq_nonneg z.im]

private theorem first_block (z : ℂ) (hz : 0 ≤ z.re) (hz' : z.re ≤ 3)
    (m : ℕ) (hm : m ≤ 4) :
    ∏ j ∈ range m, factorSq z j ≤ (8 * (1+|z.im|))^8 := by
  have h := prod_le_prod (s := range m) (f := factorSq z)
    (g := fun _ => (8 * (1+|z.im|))^2) (fun _ _ => sq_nonneg _)
    (fun j hj => first_factor z hz hz' j ((mem_range.mp hj).trans_le hm))
  rw [prod_const, card_range, ← pow_mul] at h
  exact h.trans (pow_le_pow_right₀ (by linarith [abs_nonneg z.im]) (by omega))

private theorem tail_factor {a : ℝ} (z : ℂ) (hz : a ≤ z.re) (hz' : z.re ≤ 3)
    (j : ℕ) : factorSq z (4+j) ≤
      ((4-a+j)/(4+1/2+j))^2 * (1+z.im^2/((j:ℝ)+1)^2) := by
  have hj : 0 ≤ (j:ℝ) := by positivity
  have h₁ : (4+(j:ℝ)-z.re)^2 ≤ (4-a+j)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have h₂ : ((j:ℝ)+1)^2 ≤ (4-a+j)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have h₃ : z.im^2 ≤ (4-a+j)^2 * (z.im^2 / ((j:ℝ)+1)^2) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
  rw [factorSq_eq, Nat.cast_add, Nat.cast_ofNat, div_pow, div_mul_eq_mul_div,
    show 1/2+(4+(j:ℝ)) = 4+1/2+j by ring, mul_add, mul_one]
  exact div_le_div_of_nonneg_right (add_le_add h₁ h₃) (sq_nonneg _)

private def negRatio (a : ℝ) (n : ℕ) := poch (4-a) n / poch (4+1/2) n

private theorem tail_block {a : ℝ} (z : ℂ) (hz : a ≤ z.re) (hz' : z.re ≤ 3)
    (n : ℕ) : ∏ j ∈ range n, factorSq z (4+j) ≤
      (negRatio a n)^2 * ∏ j ∈ range n, (1+z.im^2/((j:ℝ)+1)^2) := by
  have h := prod_le_prod (s := range n) (fun j _ => show 0 ≤ factorSq z (4+j) from
    sq_nonneg _) (fun j _ => tail_factor z hz hz' j)
  rw [prod_mul_distrib, prod_pow, prod_div_distrib] at h
  exact h

private theorem negRatio_summable (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
    Summable (fun k : ℕ => ((k:ℝ)+1) * (negRatio a (k-3))^4) := by
  apply (summable_nat_add_iff 3).mp
  have hp {x : ℝ} (hx : 0 < x) (m : ℕ) : x ≠ -(m:ℝ) := by
    linarith [show 0 ≤ (m:ℝ) by positivity]
  have hr := poch_ratio_limit (4-a) (4+1/2) (hp (by linarith)) (hp (by norm_num))
  have h := ((tendsto_natCast_atTop_atTop.const_div_atTop 4).const_add 1).mul (hr.pow 4)
  have hl : Tendsto (fun k : ℕ => (k:ℝ)^(1+4*a) *
      ((((k+3:ℕ):ℝ)+1) * (negRatio a (k+3-3))^4)) atTop
      (𝓝 ((1+0)*(Gamma (4+1/2) / Gamma (4-a))^4)) := by
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [Nat.add_sub_cancel, negRatio, Nat.cast_add, Nat.cast_ofNat, mul_pow,
      ← Real.rpow_mul_natCast (Nat.cast_nonneg k),
      show (4+1/2-(4-a))*(↑(4:ℕ):ℝ) = 1+4*a+1 by push_cast; ring,
      Real.rpow_add (by positivity : (0:ℝ) < k), Real.rpow_one]
    field_simp
    ring
  have hz : ∀ᶠ k : ℕ in atTop, (k:ℝ)^(1+4*a) ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with k hk using by positivity
  exact summable_of_isBigO_nat
    (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 1+4*a))
    ((isBigO_mul_iff_isBigO_div hz).mp (hl.isBigO_one ℝ))

private theorem ratio_sq_bound {a : ℝ} (ha : 0 < a) (k : ℕ) (z : ℂ)
    (hz : a ≤ z.re) (hz' : z.re ≤ 3) :
    ‖pochC (-z) (k+1) / pochC (1/2) (k+1)‖^2 ≤
      (8 * (1+|z.im|))^8 * ((negRatio a (k-3))^2 * exp (π * |z.im|)) := by
  unfold pochC
  rw [← prod_div_distrib, norm_prod, ← prod_pow]
  change (∏ j ∈ range (k+1), factorSq z j) ≤ _
  by_cases hk : 3 ≤ k
  · rw [show k+1 = 4+(k-3) by omega, prod_range_add]
    have ht := (tail_block z hz hz' (k-3)).trans
      (mul_le_mul_of_nonneg_left (euler_product_bound z.im (k-3)) (sq_nonneg _))
    exact mul_le_mul (first_block z (ha.le.trans hz) hz' 4 le_rfl) ht
      (prod_nonneg fun _ _ => sq_nonneg _) (by positivity)
  · have h0 : negRatio a (k-3) = 1 := by
      rw [Nat.sub_eq_zero_of_le (by omega)]
      simp [negRatio, poch]
    rw [h0, one_pow, one_mul]
    exact (first_block z (ha.le.trans hz) hz' (k+1) (by omega)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))

private theorem prefactor_bound (k : ℕ) (z : ℂ) (hz : 0 ≤ z.re) (hz' : z.re ≤ 3) :
    ‖8*z*(-4*((k:ℂ)+1)+2*z+1)‖ ≤ 416*((k:ℝ)+1)*(1+|z.im|)^2 := by
  have hnorm : ‖z‖ ≤ 4*(1+|z.im|) := by
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    rw [abs_of_nonneg hz]
    linarith [abs_nonneg z.im]
  have hk : 0 ≤ (k:ℝ) := by positivity
  have hlin : ‖-4*((k:ℂ)+1)+2*z+1‖ ≤ 13*((k:ℝ)+1)*(1+|z.im|) := by
    refine (norm_add_le _ _).trans ((add_le_add_right (norm_add_le _ _) _).trans ?_)
    rw [norm_mul, norm_mul, norm_neg, norm_one,
      show ‖(k:ℂ)+1‖ = (k:ℝ)+1 by
        simpa only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one] using
          Complex.norm_of_nonneg (show 0 ≤ (k:ℝ)+1 by positivity)]
    norm_num
    nlinarith [abs_nonneg z.im, mul_nonneg hk (abs_nonneg z.im)]
  rw [norm_mul, norm_mul]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)) hlin
    (norm_nonneg _) (by positivity)).trans ?_
  norm_num
  exact le_of_eq (by ring)

/-- A summable bound on the negative half of the bilateral series, uniform
on every closed strip with real parts from `a` to three. -/
theorem vn_bound (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
    ∃ (M : ℕ → ℝ) (N : ℕ), Summable M ∧ ∀ (k : ℕ) (z : ℂ),
      a ≤ z.re → z.re ≤ 3 →
      ‖vn z k‖ ≤ M k * (1+|z.im|)^N * Real.exp (2*Real.pi*|z.im|) := by
  refine ⟨_, 18, (negRatio_summable a ha ha').mul_left (416 * 8^16), ?_⟩
  intro k z hz hz'
  have hratio := pow_le_pow_left₀ (sq_nonneg _) (ratio_sq_bound ha k z hz hz') 2
  rw [← pow_mul, show 2*2 = 4 by rfl] at hratio
  rw [vn, norm_mul, norm_pow]
  refine (mul_le_mul (prefactor_bound k z (ha.le.trans hz) hz') hratio
    (by positivity) (by positivity)).trans ?_
  rw [show 2*π*|z.im| = (↑(2:ℕ):ℝ)*(π*|z.im|) by norm_num; ring,
    Real.exp_nat_mul]
  exact le_of_eq (by ring)

end Sun524

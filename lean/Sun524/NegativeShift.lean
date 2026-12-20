import Sun524.Bilateral

/-! # The negative half of the second WZ pair -/

noncomputable section
namespace Sun524
open Filter
open scoped Topology

private def bn (t : ℝ) (k : ℕ) :=
  (poch (-t) k / poch (1/2) k)^4

private def Zn (t : ℝ) (k : ℕ) :=
  (8*(k:ℝ)^2 - (24*t+4)*k + p t) * bn t k

private theorem WZ2_neg (t : ℝ) (ht : 0 < t) (k : ℕ) :
    Vneg t k + q t * Vneg (t+1) k = Zn t (k+1) - Zn t k := by
  have hs : poch (-(t+1)) (k+1) = -(t+1) * poch (-t) k := by
    rw [Nat.add_comm, poch_add, Nat.cast_one, show -(t+1)+1 = -t by ring]
    simp [poch]
  simp only [Vneg, q, Zn, p, bn, hs, poch_succ, Nat.cast_succ]
  have hp : 0 < poch (1/2) k := Finset.prod_pos fun _ _ => by positivity
  field_simp
  ring

private theorem bn_limit (t : ℝ) (ht : 0 < t) (ht' : t < 1/12) :
    Tendsto (fun k : ℕ => (k:ℝ)^(2+4*t) * bn t k) atTop
      (𝓝 ((Real.Gamma (1/2) / Real.Gamma (-t))^4)) := by
  have hp (m : ℕ) : -t ≠ -(m:ℝ) := by
    cases m with
    | zero => simpa using ht.ne'
    | succ m => rw [Nat.cast_succ]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have h := poch_ratio_limit (-t) (1/2) hp
    (fun m => by linarith [Nat.cast_nonneg (α := ℝ) m])
  refine (h.pow 4).congr' (Eventually.of_forall fun k => ?_)
  rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg k),
    show (1/2 - -t)*(↑(4:ℕ):ℝ) = 2+4*t by push_cast; ring]
  rfl

private theorem Zn_tendsto (t : ℝ) (ht : 0 < t) (ht' : t < 1/12) :
    Tendsto (Zn t) atTop (𝓝 0) := by
  have hpow : Tendsto (fun k : ℕ => (k:ℝ)^(-(4*t))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity : 0 < 4*t)).comp tendsto_natCast_atTop_atTop
  have hscaled : Tendsto (fun k : ℕ => (k:ℝ)^2 * bn t k) atTop (𝓝 0) := by
    simpa only [zero_mul] using (hpow.mul (bn_limit t ht ht')) |>.congr' (f₂ :=
      fun k : ℕ => (k:ℝ)^2 * bn t k) (by
        filter_upwards [eventually_gt_atTop 0] with k hk
        rw [← mul_assoc, ← Real.rpow_add (by positivity : 0 < (k:ℝ)),
          show -(4*t)+(2+4*t) = (↑(2:ℕ):ℝ) by push_cast; ring, Real.rpow_natCast])
  have hi : Tendsto (fun k : ℕ => (k:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := (((hi.const_mul (24*t+4)).const_sub 8).add ((hi.pow 2).const_mul (p t))).mul hscaled
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  unfold Zn
  field_simp

private theorem Vneg_nonpos (t : ℝ) (ht : 0 < t) (ht' : t < 3/2) (k : ℕ) :
    Vneg t k ≤ 0 := by
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
    (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])) (by positivity)

private theorem negative_pair (t : ℝ) (ht : 0 < t) (ht' : t < 1/12) :
    HasSum (fun k => Vneg t k + q t * Vneg (t+1) k) (-p t) := by
  have hq : 0 < q t := by unfold q; positivity
  have hs : HasSum (fun k => -(Vneg t k + q t * Vneg (t+1) k)) (p t) := by
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun k => neg_nonneg.mpr
      (add_nonpos (Vneg_nonpos t ht (by linarith) k)
        (mul_nonpos_of_nonneg_of_nonpos hq.le (Vneg_nonpos _ (by positivity) (by linarith) k)))) _).2
    simp_rw [WZ2_neg t ht, neg_sub, Finset.sum_range_sub']
    simpa only [sub_zero, show Zn t 0 = p t by simp [Zn, bn, poch]] using
      (Zn_tendsto t ht ht').const_sub (Zn t 0)
  simpa using hs.neg

/-- Convergence also holds one period to the right. -/
theorem Vneg_summable_shift (t : ℝ) (ht : 0 < t) (ht' : t < 1/12) :
    Summable (Vneg (t+1)) := by
  apply (summable_mul_left_iff (show q t ≠ 0 by unfold q; positivity)).mp
  simpa using (negative_pair t ht ht').summable.sub (Vneg_summable t ht ht')

/-- The negative half contributes the opposite boundary term to `Y_recurrence`. -/
theorem negative_shift (t : ℝ) (ht : 0 < t) (ht' : t < 1/12) :
    (∑' k : ℕ, Vneg t k) + q t * (∑' k : ℕ, Vneg (t+1) k) = -p t :=
  ((Vneg_summable t ht ht').hasSum.add
    ((Vneg_summable_shift t ht ht').hasSum.mul_left (q t))).unique (negative_pair t ht ht')

end Sun524

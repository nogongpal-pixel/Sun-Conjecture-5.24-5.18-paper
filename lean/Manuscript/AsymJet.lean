import Manuscript.Small
import Manuscript.Asym
import Manuscript.PullGreen

/-! # Euler derivatives of the endpoint asymptotics

The Wronskian gives the first Euler derivative of the logarithmic
solution. The second-order equation supplies both second derivatives.
We then use the product rules to control the three symmetric products.
-/

noncomputable section
open Filter Set Topology Asymptotics Real
namespace Sun518.MS

private abbrev right0 := 𝓝[>] (0:ℝ)
private def wt (q : ℝ) := 1 + |L q|
private def err (q : ℝ) := q * wt q
private def err₂ (q : ℝ) := q * (1+|L q|^2)
private def bZ : ℝ := -1/(2*π)

private theorem one_wt : (fun _ => (1:ℝ)) =O[right0] wt :=
  IsBigO.of_bound' (Eventually.of_forall fun q => by
    simp [wt, norm_eq_abs, abs_of_nonneg (show 0 ≤ 1+|L q| by positivity)])

private theorem L_wt : L =O[right0] wt :=
  IsBigO.of_bound' (Eventually.of_forall fun q => by
    simp [wt, norm_eq_abs, abs_of_nonneg (show 0 ≤ 1+|L q| by positivity)])

private theorem q_err : (fun q => q) =O[right0] err :=
  ((isBigO_refl (fun q : ℝ => q) right0).mul one_wt).congr_left fun _ => mul_one _

private theorem err_wt : err =O[right0] wt :=
  ((to_zero.isBigO_one ℝ).mul (isBigO_refl wt right0)).congr_right fun _ => one_mul _

private theorem times_wt {f g : ℝ → ℝ} (hf : f =O[right0] err) (hg : g =O[right0] wt) :
    (fun q => f q * g q) =O[right0] err₂ := by
  refine (hf.mul hg).trans (IsBigO.of_bound 2 (near0.mono fun q hq => ?_))
  have h := hq.1
  unfold err err₂ wt
  rw [norm_of_nonneg (by positivity), norm_of_nonneg (by positivity)]
  nlinarith [mul_nonneg h.le (sq_nonneg (1-|L q|))]

private theorem promote {f : ℝ → ℝ} (hf : f =O[right0] err) : f =O[right0] err₂ :=
  (times_wt hf one_wt).congr_left fun _ => mul_one _

private theorem G_wt : G =O[right0] wt := (G_limit.isBigO_one ℝ).trans one_wt

theorem Z_asym : (fun q => Z q + L q/(2*π)) =O[𝓝[>] (0:ℝ)]
    (fun q => q * (1 + |L q|)) := by
  refine ((reg_small.mul G_wt).sub ((G_small.mul L_wt).const_mul_left (1/(2*π)))).congr'
    (near0.mono fun q hq => ?_) (Eventually.of_forall fun _ => rfl)
  have hp := G_pos q hq.1 hq.2.le
  unfold reg
  field_simp
  ring

private theorem Z_err : (fun q => Z q - bZ * L q) =O[right0] err :=
  Z_asym.congr_left fun q => by unfold bZ; ring

private theorem Z_wt : Z =O[right0] wt :=
  ((Z_err.trans err_wt).add (L_wt.const_mul_left bZ)).congr_left fun _ => sub_add_cancel _ _

private theorem tG_err : theta G =O[right0] err :=
  (((isBigO_refl (fun q : ℝ => q) right0).mul (Gd_limit.isBigO_one ℝ)).congr_right
    (fun _ => mul_one _)).trans q_err

private theorem tG_wt : theta G =O[right0] wt := tG_err.trans err_wt
private theorem tZ_wt : theta Z =O[right0] wt :=
  (thetaZ_limit.isBigO_one ℝ).trans one_wt

private theorem tZ_err : (fun q => theta Z q - bZ) =O[right0] err := by
  let a : ℝ → ℝ := fun q => bZ / (√(1-q) * G q)
  have ha : DifferentiableAt ℝ a 0 :=
    (differentiableAt_const _).div
      ((((differentiableAt_const _).sub differentiableAt_fun_id).sqrt
        (by simp)).mul G_at_zero.differentiableAt) (by simp [G_zero])
  have ha₀ : a 0 = bZ := by simp [a, G_zero]
  have hrem : (fun q => a q - bZ) =O[right0] err := by
    refine IsBigO.trans ?_ q_err
    simpa only [ha₀, sub_zero] using
      (ha.hasDerivAt.isBigO_sub.mono (nhdsWithin_le_nhds (s := Ioi 0)))
  have ht : (fun q => theta G q / G q) =O[right0] (fun q => q) := by
    have hlim := Gd_limit.div G_limit one_ne_zero
    exact (((isBigO_refl (fun q : ℝ => q) right0).mul (hlim.isBigO_one ℝ)).congr_right
      (fun _ => mul_one _)).congr_left fun q => by simp only [theta, Pi.div_apply]; ring
  refine (hrem.add (ht.mul Z_wt)).congr' (near0.mono fun q hq => ?_)
    (Eventually.of_forall fun _ => rfl)
  have hp := G_pos q hq.1 hq.2.le
  have hs := sqrt_pos.mpr (sub_pos.mpr hq.2)
  have hw := W_GZ hq.1 hq.2
  unfold W at hw
  unfold a bZ
  field_simp at hw ⊢
  linear_combination -hw

private theorem theta2_err {f : ℝ → ℝ} (h : ∀ q : ℝ, 0 < q → q < 1 → Second f q)
    (hf : f =O[right0] wt) (ht : theta f =O[right0] wt) :
    theta (theta f) =O[right0] err := by
  have hd := ((to_zero.const_sub 1).inv₀ (by norm_num)).isBigO_one ℝ
  have hm := ht.const_mul_left (1/2:ℝ) |>.add (hf.const_mul_left (5/144:ℝ))
  have hc := (isBigO_refl (fun q : ℝ => q) right0).mul hm
  refine ((hc.mul hd).congr_right (fun _ => mul_one _)).congr'
    (near0.mono fun q hq => ?_) (Eventually.of_forall fun _ => rfl)
  have hh := (h q hq.1 hq.2).2.2
  dsimp only [Pi.inv_apply]
  rw [← div_eq_mul_inv, div_eq_iff (sub_pos.mpr hq.2).ne']
  linear_combination -hh

private theorem GG : phi 0 = fun q => 1 * G q * G q := by
  ext q
  simp [phi, sq]

private theorem ZZ : phi 2 = fun q => 2*π^2 * Z q * Z q := by
  ext q
  simp [phi, sq, mul_assoc]

private theorem G_near {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ z in 𝓝 q, Second G z :=
  (isOpen_Ioo.eventually_mem hq).mono fun z hz => G_second z hz.1 hz.2

private theorem Z_near {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ z in 𝓝 q, Second Z z :=
  (isOpen_Ioo.eventually_mem hq).mono fun z hz => Z_second z hz.1 hz.2

private theorem jet1_est (j : ℕ) (hj : j ≤ 2) :
    (fun q => jet (phi j) q 1 -
      (if 1 ≤ j then L q^(j-1) / (j-1).factorial else 0)) =O[right0] err₂ := by
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl | rfl | rfl
  · refine ((times_wt tG_err G_wt).const_mul_left 2).congr'
      (near0.mono fun q hq => ?_) (Eventually.of_forall fun _ => rfl)
    have hg := G_second q hq.1 hq.2
    simp only [GG, prod_jet1 _ hg hg]
    norm_num
    ring
  · have hh := ((times_wt tG_err Z_wt).add
      (times_wt (G_small.trans q_err) tZ_wt)).add (promote tZ_err)
    refine (hh.const_mul_left (-2*π)).congr' (near0.mono fun q hq => ?_)
      (Eventually.of_forall fun _ => rfl)
    have hg := G_second q hq.1 hq.2
    have hz := Z_second q hq.1 hq.2
    simp only [show phi 1 = (fun z => -2*π*G z*Z z) from rfl, prod_jet1 _ hg hz]
    norm_num [bZ]
    field_simp
    ring
  · have hh := (times_wt tZ_err Z_wt).add ((promote Z_err).const_mul_left bZ)
    refine (hh.const_mul_left (4*π^2)).congr' (near0.mono fun q hq => ?_)
      (Eventually.of_forall fun _ => rfl)
    have hz := Z_second q hq.1 hq.2
    simp only [ZZ, prod_jet1 _ hz hz]
    norm_num [bZ]
    field_simp
    ring

private theorem jet2_est (j : ℕ) (hj : j ≤ 2) :
    (fun q => jet (phi j) q 2 -
      (if 2 ≤ j then L q^(j-2) / (j-2).factorial else 0)) =O[right0] err₂ := by
  have hgg := theta2_err G_second G_wt tG_wt
  have hzz := theta2_err Z_second Z_wt tZ_wt
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl | rfl | rfl
  · have hh := (times_wt hgg G_wt).add (times_wt tG_err tG_wt)
    refine (hh.const_mul_left 2).congr' (near0.mono fun q hq => ?_)
      (Eventually.of_forall fun _ => rfl)
    simp only [GG, prod_jet2 _ (G_near hq) (G_near hq)]
    norm_num
    ring
  · have hh := ((times_wt hgg Z_wt).add
      ((times_wt tG_err tZ_wt).const_mul_left 2)).add (times_wt hzz G_wt)
    refine (hh.const_mul_left (-2*π)).congr' (near0.mono fun q hq => ?_)
      (Eventually.of_forall fun _ => rfl)
    simp only [show phi 1 = (fun z => -2*π*G z*Z z) from rfl,
      prod_jet2 _ (G_near hq) (Z_near hq)]
    norm_num
    ring
  · have hb : (fun _ => bZ) =O[right0] wt :=
      (one_wt.const_mul_left bZ).congr_left fun _ => mul_one _
    have hh := (times_wt hzz Z_wt).add (times_wt tZ_err (tZ_wt.add hb))
    refine (hh.const_mul_left (4*π^2)).congr' (near0.mono fun q hq => ?_)
      (Eventually.of_forall fun _ => rfl)
    simp only [ZZ, prod_jet2 _ (Z_near hq) (Z_near hq)]
    norm_num [bZ]
    field_simp
    ring

/-- Formula (5.2), with its first and second Euler derivatives. -/
theorem phi_asym_jet (j : ℕ) (hj : j ≤ 2) (k : ℕ) (hk : k ≤ 2) :
    (fun q => jet (phi j) q k -
      (if k ≤ j then L q^(j-k) / (j-k).factorial else 0)) =O[𝓝[>] (0:ℝ)]
        (fun q => q*(1+|L q|^2)) := by
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl | rfl | rfl
  · simpa only [jet, Function.iterate_zero_apply, Nat.zero_le, if_true, Nat.sub_zero]
      using phi_asym j hj
  · exact jet1_est j hj
  · exact jet2_est j hj

end Sun518.MS

import Manuscript.GINormalize

/-! # Endpoint expansion (5.2)

The Gauss equation and the independently normalized logarithmic
solution give all three leading terms used in the comparison at infinity.
-/
noncomputable section
open Filter Set Topology Asymptotics Real
namespace Sun518.MS

theorem G_small : (fun q => G q - 1) =O[𝓝[>] (0:ℝ)] (fun q => q) := by
  simpa only [G_zero, sub_zero] using
    (G_at_zero.differentiableAt.hasDerivAt.isBigO_sub.mono (nhdsWithin_le_nhds (s := Ioi 0)))

private abbrev at0 := 𝓝[>] (0:ℝ)
private def s (q : ℝ) := 1 + |L q|
private def z (q : ℝ) := -2*π*Z q
private theorem one_s : (fun _ => (1:ℝ)) =O[at0] s :=
  IsBigO.of_bound' (Eventually.of_forall fun q => by
    simp only [s, Real.norm_eq_abs, abs_one, abs_of_nonneg (show 0 ≤ 1+|L q| by positivity)]
    exact le_add_of_nonneg_right (abs_nonneg _))
private theorem l_s : L =O[at0] s :=
  IsBigO.of_bound' (Eventually.of_forall fun q => by
    simp only [s, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 1+|L q| by positivity)]
    exact le_add_of_nonneg_left zero_le_one)
private theorem g_s : G =O[at0] s := (G_limit.isBigO_one ℝ).trans one_s

private theorem z_err : (fun q => z q - L q) =O[at0] (fun q => q*s q) := by
  refine ((G_small.mul l_s).sub ((reg_small.mul g_s).const_mul_left (2*π))).congr'
    (near0.mono fun q hq => ?_) (Eventually.of_forall fun _ => rfl)
  have hp := G_pos q hq.1 hq.2.le
  unfold z reg
  field_simp
  ring

private theorem qs_s : (fun q => q*s q) =O[at0] s :=
  ((to_zero.isBigO_one ℝ).mul (isBigO_refl s at0)).congr_right fun _ => one_mul _
private theorem z_s : z =O[at0] s :=
  ((z_err.trans qs_s).add l_s).congr_left fun _ => sub_add_cancel _ _
private theorem s2 : (fun q => q*s q*s q) =O[at0] (fun q => q*(1+|L q|^2)) := by
  refine IsBigO.of_bound 2 (near0.mono fun q hq => ?_)
  have h := hq.1
  simp only [s, Real.norm_of_nonneg (by positivity : 0 ≤ q * (1+|L q|) * (1+|L q|)),
    Real.norm_of_nonneg (by positivity : 0 ≤ q * (1+|L q|^2))]
  nlinarith [mul_nonneg h.le (sq_nonneg (1-|L q|))]

theorem phi_asym (j : ℕ) (hj : j ≤ 2) :
    (fun q => phi j q - L q^j / j.factorial) =O[𝓝[>] (0:ℝ)]
      (fun q => q*(1+|L q|^2)) := by
  have hb : (fun q => q*s q) =O[at0] (fun q => q*(1+|L q|^2)) :=
    (((isBigO_refl (fun q => q*s q) at0).mul one_s).congr_left
      (fun _ => mul_one _)).trans s2
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl | rfl | rfl
  · exact ((G_small.mul (g_s.add one_s)).trans hb).congr_left fun q => by simp [phi]; ring
  · exact (((G_small.mul z_s).add z_err).trans hb).congr_left fun q => by simp [phi,z]; ring
  · exact (((z_err.mul (z_s.add l_s)).const_mul_left (1/2:ℝ)).trans s2).congr_left fun q => by
      norm_num [phi,z,Nat.factorial]
      ring

end Sun518.MS

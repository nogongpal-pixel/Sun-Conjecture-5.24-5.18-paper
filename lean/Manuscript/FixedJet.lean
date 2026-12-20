import Manuscript.Matching

/-! # Euler derivatives of the fixed-point expansion of Section 6

The matching solution agrees through the second Euler derivative. In
the third derivative, the source contributes exactly the additional term
`t^3 * exp (t * L b) / (1 - b)`.
-/

noncomputable section
open Real Filter Topology Asymptotics
namespace Sun518.MS

theorem matched_third (t b : ℝ) (ht : 0 < t) (hb : 0 < b) (hb' : b < 1) :
    jet (F t) b 3 = abg t b 0 * jet (phi 0) b 3 + abg t b 1 * jet (phi 1) b 3 +
      abg t b 2 * jet (phi 2) b 3 + t^3 * exp (t*L b) / (1-b) := by
  have h := F_op t ht b hb hb'
  have h₀ := (phi_hom 0 hb hb').2
  have h₁ := (phi_hom 1 hb hb').2
  have h₂ := (phi_hom 2 hb hb').2
  unfold op at h h₀ h₁ h₂
  have hx := matched t b ht hb hb'
  rw [hx 0 (by decide), hx 1 (by decide), hx 2 (by decide)] at h
  rw [← sub_eq_iff_eq_add', eq_div_iff (sub_pos.mpr hb').ne']
  linear_combination h - abg t b 0 * h₀ - abg t b 1 * h₁ - abg t b 2 * h₂

private theorem jet_mismatch (b : ℝ) (hb : 0 < b) (hb' : b < 1) (j : ℕ) (hj : j ≤ 3) :
    (fun t => jet (F t) b j - (abg t b 0 * jet (phi 0) b j +
      abg t b 1 * jet (phi 1) b j + abg t b 2 * jet (phi 2) b j))
      =O[𝓝[>] (0:ℝ)] (fun t => t^3) := by
  rcases hj.eq_or_lt with rfl | hj
  · have hc : Continuous (fun t => exp (t*L b) / (1-b)) := by fun_prop
    have he := ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).isBigO_one ℝ
    refine (he.mul (isBigO_refl _ _)).congr' ?_ (Eventually.of_forall fun _ => one_mul _)
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [matched_third t b ht hb hb']
    ring
  apply IsBigO.of_bound 0
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [matched t b ht hb hb' j (by omega), sub_self, norm_zero, zero_mul]

theorem fixed_jet (b : ℝ) (hb : 0 < b) (hb' : b < 1) (j : ℕ) (hj : j ≤ 3) :
    (fun t => jet (F t) b j -
      (jet (phi 0) b j + t*jet (phi 1) b j + t^2*jet (phi 2) b j))
      =O[𝓝[>] (0:ℝ)] (fun t => t^3) := by
  have h (k : ℕ) (hk : k ≤ 2) := (abg_expansion hb hb'.le k hk).const_mul_left (jet (phi k) b j)
  have he := ((h 0 (by decide)).add (h 1 (by decide))).add (h 2 (by decide))
  exact ((jet_mismatch b hb hb' j hj).add he).congr_left fun t => by ring

end Sun518.MS

import Manuscript.PullPair
import Manuscript.PullMatrix
import Manuscript.BranchLimit

/-! # Uniqueness on the decreasing branch via the third-order equation

The pullback identity and Green's formula make the three coordinates
constant. The normalized limits of G and Z then separate the constant,
logarithmic and quadratic-logarithmic terms at infinity.
-/

noncomputable section
open Real Filter Topology Set
namespace Sun518.MS

private def upperPair (j i : ℕ) (h : ℝ) : ℝ :=
  pair (p h) (pull h (jet (phi j) (r h))) (jet (phi i) (p h))

private theorem upperPair_deriv (j i : ℕ) (h : ℝ) (hh : 512 < h) :
    HasDerivAt (upperPair j i) 0 h := by
  have hh' : 64 ≤ h := by linarith
  have hr := phi_hom j (r_pos h hh') ((r_le_u h hh').trans_lt (by norm_num [u]))
  have hp := phi_hom i (p_pos h hh') (p_lt_one h hh' hh.ne')
  simpa only [upperPair, hr.2, hp.2, mul_zero, zero_mul, add_zero] using
    pull_pair_deriv hh' hh.ne' hr.1 hp.1

private theorem upperPair_const (j i : ℕ) (h : ℝ) (hh : 512 < h) :
    upperPair j i h = upperPair j i 513 :=
  isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun s hs => (upperPair_deriv j i s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (upperPair_deriv j i s hs).deriv) hh (by norm_num : (512:ℝ) < 513)

private theorem pair_sub_scale (q c : ℝ) (x y z : ℕ → ℝ) :
    pair q (fun k => x k - c*y k) z = pair q x z - c*pair q y z := by
  unfold pair
  ring

private theorem upper_expansion (j : ℕ) (hj : j ≤ 2) :
    ∃ a b c : ℝ, ∀ h : ℝ, 512 < h →
      M h * phi j (r h) - 2^j * phi j (p h) =
        a*phi 0 (p h) + b*phi 1 (p h) + c*phi 2 (p h) := by
  let coeff (i : ℕ) := upperPair j i 513 - 2^j * (if j+i = 2 then (-1:ℝ)^j else 0)
  refine ⟨coeff 2, -coeff 1, coeff 0, fun h hh => ?_⟩
  have hh' : 64 ≤ h := by linarith
  have hp := p_pos h hh'
  have hp' := p_lt_one h hh' hh.ne'
  let x (k : ℕ) := pull h (jet (phi j) (r h)) k - 2^j * jet (phi j) (p h) k
  have hc (i : ℕ) (hi : i ≤ 2) : pair (p h) x (jet (phi i) (p h)) = coeff i := by
    rw [show x = (fun k => pull h (jet (phi j) (r h)) k - 2^j * jet (phi j) (p h) k) from rfl,
      pair_sub_scale, pair_phi hp hp' j i hj hi]
    exact congrArg (fun v => v - 2^j * (if j+i = 2 then (-1:ℝ)^j else 0))
      (upperPair_const j i h hh)
  have he := reconstruct hp hp' x 0 (by decide)
  simpa [Finset.sum_range_succ, hc 0 (by decide), hc 1 (by decide), hc 2 (by decide),
    show ∀ v, jet v (p h) 0 = v (p h) from fun _ => rfl] using he

private theorem upper_independent {a b c : ℝ}
    (hz : Tendsto (fun h => a*phi 0 (p h) + b*phi 1 (p h) + c*phi 2 (p h)) atTop (𝓝 0)) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hg : Tendsto (fun h => G (p h)) atTop (𝓝 1) := G_limit.comp p_top_right
  have hl : Tendsto (fun h => log (p h)) atTop atBot := tendsto_log_nhdsGT_zero.comp p_top_right
  have ht : Tendsto (fun h => Z (p h) / log (p h)) atTop (𝓝 (-1/(2*π))) :=
    Z_log_limit.comp p_top_right
  have h₀ : Tendsto (fun h => a*phi 0 (p h)) atTop (𝓝 a) := by
    simpa only [phi, one_pow, mul_one] using (hg.pow 2).const_mul a
  have h₁ : Tendsto (fun h => b*phi 1 (p h)/log (p h)) atTop (𝓝 b) := by
    have h := ((hg.const_mul (-2*π)).mul ht).const_mul b
    rw [show b * (-2*π*1*(-1/(2*π))) = b by field_simp] at h
    simpa only [phi, ← mul_div_assoc] using h
  have h₂ : Tendsto (fun h => c*phi 2 (p h)/log (p h)^2) atTop (𝓝 (c/2)) := by
    have h := ((ht.pow 2).const_mul (2*π^2)).const_mul c
    rw [show c*(2*π^2*(-1/(2*π))^2) = c/2 by field_simp] at h
    simpa only [phi, div_pow, ← mul_div_assoc] using h
  have h' := (hz.sub h₀).div_atBot hl
  have hc : c/2 = 0 := tendsto_nhds_unique h₂
    ((h'.sub h₁).div_atBot hl |>.congr' (Eventually.of_forall fun _ => by ring))
  have hc' : c = 0 := by linarith
  have hb : b = 0 := tendsto_nhds_unique h₁
    (h'.congr' (Eventually.of_forall fun _ => by simp [hc']))
  exact ⟨tendsto_nhds_unique h₀ (by simpa [hc', hb] using hz), hb, hc'⟩

/-- Section 5, decreasing branch. Once the difference tends to zero, the
third-order pullback determines the transformation on the entire branch. -/
theorem upper_from_limit (j : ℕ) (hj : j ≤ 2)
    (hlim : Tendsto (fun h => M h * phi j (r h) - 2^j * phi j (p h)) atTop (𝓝 0))
    (h : ℝ) (hh : 512 < h) : M h * phi j (r h) = 2^j * phi j (p h) := by
  obtain ⟨a, b, c, he⟩ := upper_expansion j hj
  obtain ⟨ha, hb, hc⟩ := upper_independent (a := a) (b := b) (c := c)
    (hlim.congr' ((eventually_gt_atTop (512:ℝ)).mono he))
  exact sub_eq_zero.mp (by simp [he h hh, ha, hb, hc])

end Sun518.MS

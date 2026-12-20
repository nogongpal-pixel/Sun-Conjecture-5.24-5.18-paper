import Manuscript.Asym
import Manuscript.BranchCont
import Manuscript.BranchLimit

/-! # The third-order branch comparison of Section 5

Compare the leading logarithmic polynomials of the two solutions.
The endpoint estimates come from the independent normalization of
the Gauss solutions.

Once the third-order identities hold above the turning point, positivity
recovers the two Gauss solutions, and the signed root continues them
through the turning point.
-/

open Filter Topology Asymptotics Real
namespace Sun518.MS

private theorem root_log_decay :
    Tendsto (fun q => √q*L q) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hl := (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ) < 1/2)).sub
    (to_zero.sqrt.mul_const (log 1728))
  simp only [← sqrt_eq_rpow, sqrt_zero, zero_mul, sub_zero] at hl
  refine hl.congr' (near0.mono fun q hq => ?_)
  dsimp only
  rw [L, log_div hq.1.ne' (by norm_num)]
  ring

private theorem log_pow_decay (j : ℕ) (hj : j ≤ 2) :
    Tendsto (fun q => q*L q^j) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl | rfl | rfl
  · simpa only [pow_zero, mul_one] using to_zero
  · have h := to_zero.sqrt.mul root_log_decay
    rw [mul_zero] at h
    exact h.congr' (near0.mono fun q hq => by
      dsimp only
      rw [← mul_assoc, ← sq, sq_sqrt hq.1.le, pow_one])
  · have h := root_log_decay.pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at h
    exact h.congr' (near0.mono fun q hq => by dsimp only; rw [mul_pow, sq_sqrt hq.1.le])

private theorem log_pow_comparison (j : ℕ) (hj : j ≤ 2) :
    Tendsto (fun h => L (r h)^j - 2^j * L (p h)^j) atTop (𝓝 0) := by
  have he := Lr_sub_isBigO.trans_tendsto tendsto_p
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl | rfl | rfl
  · simp
  · simpa only [pow_one] using he
  · have hd : Tendsto (fun h => p h * L (p h)) atTop (𝓝 0) := by
      simpa only [pow_one, Function.comp_def] using
        (log_pow_decay 1 (by decide)).comp p_top_right
    have hb := (Lr_sub_isBigO.mul (isBigO_refl (fun h => L (p h)) atTop)).trans_tendsto hd
    have h := (he.pow 2).add (hb.const_mul 4)
    norm_num at h
    exact h.congr (fun _ => by ring)

/-- The comparison uses only the given asymptotic formula, the limits
of the parameters and their relative rates of decay. -/
theorem upper_asym_of_phi (j : ℕ) (hj : j ≤ 2)
    (ha : (fun q => phi j q - L q^j / j.factorial) =O[𝓝[>] (0:ℝ)]
      (fun q => q*(1+|L q|^2))) :
    Tendsto (fun h => M h * phi j (r h) - 2^j * phi j (p h)) atTop (𝓝 0) := by
  have herr : Tendsto (fun q => q*(1+|L q|^2)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_add, mul_one, sq_abs, add_zero] using
      to_zero.add (log_pow_decay 2 le_rfl)
  have he := ha.trans_tendsto herr
  have hd := (M_sub_one_isBigO.mul (isBigO_refl (fun h => L (p h)^j) atTop)).trans_tendsto
    ((log_pow_decay j hj).comp p_top_right)
  have hm := (tendsto_M.mul (log_pow_comparison j hj)).add (hd.const_mul (2^j))
  have hl := ((tendsto_M.mul (he.comp r_top_right)).sub
    ((he.comp p_top_right).const_mul (2^j))).add (hm.div_const (j.factorial:ℝ))
  simp only [mul_zero, sub_zero, zero_div, add_zero] at hl
  exact hl.congr (fun h => by dsimp only [Function.comp_apply]; ring)

theorem upper_asym_limit (j : ℕ) (hj : j ≤ 2) :
    Tendsto (fun h => M h * phi j (r h) - 2^j * phi j (p h)) atTop (𝓝 0) :=
  upper_asym_of_phi j hj (phi_asym j hj)

/-- The identities for the squares determine both positive Gauss solutions. -/
theorem positive_of_upper
    (upper : ∀ j : ℕ, j ≤ 2 → ∀ h : ℝ, 512 < h → M h*phi j (r h) = 2^j * phi j (p h))
    (x : ℝ) (hx : 512 < x) :
    √(M x) * G (r x) = G (p x) ∧ √(M x) * Z (r x) = 2 * Z (p x) := by
  have hl : 64 ≤ x := by linarith
  have hr₁ : r x ≤ 1 := (r_le_u x hl).trans (by norm_num [u])
  constructor
  · have hr := G_pos _ (r_pos x hl) hr₁
    have hp := G_pos _ (p_pos x hl) (p_le_one x hl)
    apply (sq_eq_sq₀ (by positivity) hp.le).mp
    rw [mul_pow, sq_sqrt (M_pos x hl).le]
    simpa only [phi, pow_zero, one_mul] using upper 0 (by decide) x hx
  · have hr := Z_pos _ (r_pos x hl) hr₁
    have hp := Z_pos _ (p_pos x hl) (p_le_one x hl)
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, sq_sqrt (M_pos x hl).le]
    apply mul_left_cancel₀ (by positivity : 2*π^2 ≠ 0)
    have hu₂ := upper 2 le_rfl x hx
    simp only [phi] at hu₂
    linear_combination hu₂

theorem continue_upper
    (upper : ∀ j : ℕ, j ≤ 2 → ∀ h : ℝ, 512 < h → M h*phi j (r h) = 2^j * phi j (p h))
    (h : ℝ) (hh : 64 ≤ h) (hu : h ≤ 512) :
    √(M h) * G (r h) = Z (p h) ∧ √(M h) * Z (r h) = 2 * G (p h) :=
  (Branch.continuation (positive_of_upper upper)).2 h hh hu

/-- Recover the increasing branch from the third-order identities on
the decreasing branch, using the analytic signed square root. -/
theorem lower_from_upper
    (upper : ∀ j : ℕ, j ≤ 2 → ∀ h : ℝ, 512 < h → M h*phi j (r h) = 2^j * phi j (p h))
    (h : ℝ) (hh : 64 ≤ h) (hu : h ≤ 512) :
    M h * phi 0 (r h) = phi 2 (p h)/(2*π^2) ∧
    M h * phi 1 (r h) = 2 * phi 1 (p h) ∧
    M h * phi 2 (r h) = 8*π^2 * phi 0 (p h) := by
  obtain ⟨e₁,e₂⟩ := continue_upper upper h hh hu
  have h₁ := congrArg (fun x => x^2) e₁
  have h₂ := congrArg (fun x => x^2) e₂
  have h₃ := congrArg₂ (· * ·) e₁ e₂
  simp only [mul_pow, sq_sqrt (M_pos h hh).le] at h₁ h₂
  dsimp only at h₃
  rw [mul_mul_mul_comm, ← sq, sq_sqrt (M_pos h hh).le] at h₃
  simp only [phi]
  refine ⟨?_, ?_, ?_⟩
  · rw [h₁]; field_simp
  · linear_combination (-2*π) * h₃
  · linear_combination (2*π^2) * h₂

end Sun518.MS

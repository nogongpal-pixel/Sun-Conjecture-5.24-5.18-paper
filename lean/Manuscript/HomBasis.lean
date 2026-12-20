import Manuscript.PullMatrix
import Manuscript.Asym

/-! # Basis and uniqueness on the open unit interval

Green's identity makes the three pairing coefficients constant. The
distinct leading powers of the logarithm imply independence, and force
every homogeneous solution tending to zero at the origin to vanish.
-/

noncomputable section
open Real Filter Topology Asymptotics Set
namespace Sun518.MS

theorem hom_basis {f : ℝ → ℝ} (hf : ∀ q : ℝ, 0 < q → q < 1 → Hom f q) :
    ∃ a b c : ℝ, ∀ q : ℝ, 0 < q → q < 1 → f q = a*phi 0 q + b*phi 1 q + c*phi 2 q := by
  let d (j : ℕ) := pair (1/2) (jet f (1/2)) (jet (phi j) (1/2))
  refine ⟨d 2, -d 1, d 0, fun q hq hq' => ?_⟩
  have hd (j : ℕ) : pair q (jet f q) (jet (phi j) q) = d j :=
    hom_pair_const hf (fun _ => phi_hom j) hq hq' (by norm_num) (by norm_num)
  have h := reconstruct hq hq' (jet f q) 0 (by decide)
  simpa [Finset.sum_range_succ, hd, show ∀ v, jet v q 0 = v q from fun _ => rfl] using h

theorem log_error_limit :
    Tendsto (fun q => q*(1+|L q|^2)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hs := (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ) < 1/2)).sub
    (to_zero.sqrt.mul_const (log 1728))
  simp only [← sqrt_eq_rpow, sqrt_zero, zero_mul, sub_zero] at hs
  have hl := to_zero.add (hs.pow 2)
  norm_num at hl
  refine hl.congr' (near0.mono fun q hq => ?_)
  dsimp only
  rw [L, log_div hq.1.ne' (by norm_num), sq_abs, mul_comm (√q), ← sub_mul, mul_pow, sq_sqrt hq.1.le]
  ring

private theorem log_polynomial_zero {a b c : ℝ}
    (h : Tendsto (fun q => a + b * L q + c * L q ^ 2 / 2) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hl : Tendsto L (𝓝[>] (0:ℝ)) atBot :=
    (tendsto_atBot_add_const_right _ (-log 1728) tendsto_log_nhdsGT_zero).congr'
      (near0.mono fun q hq => by rw [L, log_div hq.1.ne' (by norm_num), sub_eq_add_neg])
  have hn : ∀ᶠ q in 𝓝[>] (0:ℝ), L q ≠ 0 :=
    (hl.eventually (eventually_lt_atBot 0)).mono fun _ hq => hq.ne
  have h₁ : Tendsto (fun q => b + c * L q / 2) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    ((h.sub_const a).div_atBot hl).congr' (hn.mono fun q hq => by field_simp; ring)
  have hc : c/2 = 0 := tendsto_nhds_unique tendsto_const_nhds
    (((h₁.sub_const b).div_atBot hl).congr' (hn.mono fun q hq => by field_simp; ring))
  have hc' : c = 0 := by linarith
  have hb : b = 0 := by simpa [hc'] using h₁
  exact ⟨by simpa [hc', hb] using h, hb, hc'⟩

theorem phi_independent {a b c : ℝ}
    (hz : Tendsto (fun q => a*phi 0 q + b*phi 1 q + c*phi 2 q) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hr (j : ℕ) (hj : j ≤ 2) := (phi_asym j hj).trans_tendsto log_error_limit
  have ht := ((hz.sub ((hr 0 (by decide)).const_mul a)).sub
    ((hr 1 (by decide)).const_mul b)).sub ((hr 2 (by decide)).const_mul c)
  norm_num [Nat.factorial] at ht
  have hp : Tendsto (fun q => a + b * L q + c * L q ^ 2 / 2)
      (𝓝[>] (0:ℝ)) (𝓝 0) :=
    ht.congr' (Eventually.of_forall fun _ => by ring)
  exact log_polynomial_zero hp

theorem hom_unique {f : ℝ → ℝ} (hf : ∀ q : ℝ, 0 < q → q < 1 → Hom f q)
    (hz : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0)) (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
    f q = 0 := by
  obtain ⟨a, b, c, h⟩ := hom_basis hf
  obtain ⟨ha,hb,hc⟩ := phi_independent (a := a) (b := b) (c := c)
    (hz.congr' (near0.mono fun x hx => h x hx.1 hx.2))
  simp [h q hq hq', ha, hb, hc]

end Sun518.MS

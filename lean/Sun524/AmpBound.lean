import Sun524.Weights
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Global bound for the amplitude

The normalized gamma factor and its reciprocal are bounded on the
nonnegative half-line. Reflection controls the reciprocal at negative
arguments as well, including the zeros at the poles of the gamma function.
-/

open Filter Real
open scoped Topology

namespace Sun524

private theorem bounded_ray {f : ℝ → ℝ} {v : ℝ} (hc : ContinuousOn f (Set.Ici 0))
    (ht : Tendsto f atTop (𝓝 v)) :
    ∃ M : ℝ, 0 < M ∧ ∀ y : ℝ, 0 ≤ y → |f y| ≤ M := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.abs.eventually (gt_mem_nhds (lt_add_one _)))
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := 0) (b := N)).exists_bound_of_continuousOn
    (hc.mono Set.Icc_subset_Ici_self)
  refine ⟨max (|v| + 1) B, by positivity, ?_⟩
  intro y hy
  rcases le_total N y with h | h
  · exact (hN y h).le.trans (le_max_left _ _)
  simpa only [Real.norm_eq_abs] using (hB y ⟨hy, h⟩).trans (le_max_right (|v| + 1) B)

private theorem reflect_invWeight (y : ℝ) (hy : y < 0) :
    invWeight y = cos (π * y) / π * weight (-y) := by
  have h := Gamma_mul_Gamma_one_sub (y + 1 / 2)
  rw [show 1 - (y + 1 / 2) = -y + 1 / 2 by ring,
    show π * (y + 1 / 2) = π * y + π / 2 by ring, sin_add_pi_div_two] at h
  have hrec : (Gamma (y + 1 / 2))⁻¹ = cos (π * y) / π * Gamma (-y + 1 / 2) := by
    rw [← inv_div π (cos (π * y)), ← h, mul_inv,
      inv_mul_cancel_right₀ (Gamma_pos_of_pos (by linarith : 0 < -y + 1 / 2)).ne']
  rw [invWeight, div_eq_mul_inv, hrec, weight, log_neg_eq_log,
    show -y * log y - -y = -(y * log y - y) by ring, exp_neg, div_inv_eq_mul]
  ring

private theorem weight_controls (hw : Tendsto weight atTop (𝓝 (√(2 * π)))) :
    ∃ M : ℝ, 0 < M ∧ (∀ y : ℝ, 0 ≤ y → |weight y| ≤ M) ∧
      ∀ y : ℝ, |invWeight y| ≤ M := by
  have hc : ContinuousOn weight (Set.Ici 0) := by
    intro y hy
    change 0 ≤ y at hy
    have hg : ContinuousAt Gamma (y + 1 / 2) :=
      (differentiableAt_Gamma (fun n => by linarith [Nat.cast_nonneg (α := ℝ) n])).continuousAt
    exact ((hg.comp (f := fun x : ℝ => x + 1 / 2)
      (continuousAt_id.add continuousAt_const)).div
      (continuous_exp.comp (continuous_mul_log.sub continuous_id)).continuousAt
      (exp_pos _).ne').continuousWithinAt
  have hn (y : ℝ) (hy : y ∈ Set.Ici (0 : ℝ)) : weight y ≠ 0 := by
    change 0 ≤ y at hy
    exact (div_pos (Gamma_pos_of_pos (by positivity)) (exp_pos _)).ne'
  obtain ⟨M, hM, hm⟩ := bounded_ray hc hw
  obtain ⟨N, hN, hn'⟩ := bounded_ray (hc.inv₀ hn) (hw.inv₀ (by positivity))
  refine ⟨max M N, by positivity, fun y hy => (hm y hy).trans (le_max_left _ _), ?_⟩
  intro y
  rcases le_or_gt 0 y with hy | hy
  · rw [invWeight, ← inv_div]
    exact (hn' y hy).trans (le_max_right _ _)
  rw [reflect_invWeight y hy, abs_mul, abs_div, abs_of_pos pi_pos]
  refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans
    ((hm (-y) (by linarith)).trans (le_max_left _ _))
  exact (div_le_one pi_pos).2 ((abs_cos_le_one _).trans (by linarith [two_le_pi]))

private theorem weight_product_bound (hw : Tendsto weight atTop (𝓝 (√(2 * π)))) :
    ∃ B : ℝ, 0 < B ∧ ∀ x t : ℝ, 0 ≤ x → 0 ≤ t →
      |weight (x + t) ^ 4 / weight t ^ 4 * invWeight (x - 2 * t) /
        weight (3 * x + 2 * t)| ≤ B := by
  obtain ⟨M, hM, hm, hi⟩ := weight_controls hw
  refine ⟨M ^ 4 * M ^ 4 * M * M, by positivity, ?_⟩
  intro x t hx ht
  have inv (y : ℝ) : (weight y)⁻¹ = invWeight y := by rw [weight, inv_div, invWeight]
  rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, inv, inv]
  simp only [abs_mul, abs_pow]
  gcongr <;> first | exact hi _ | exact hm _ (by positivity)

private theorem factor_bound (x t : ℝ) (hx : 1 ≤ x) (ht : 0 ≤ t) :
    |(1 + 2 * (t / x)) / ((1 + t / x - 1 / (2 * x)) ^ 2 *
        (t / x + 1 / (2 * x)) ^ 2)| * (t + 1) ^ 2 ≤ 16 * x ^ 2 := by
  have hb : 1 / (2 * x) ≤ 1 / 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have ha : 0 ≤ t / x := by positivity
  have hpos : 0 < 1 + t / x - 1 / (2 * x) := by linarith
  have hnum : 1 + 2 * (t / x) ≤ 4 * (1 + t / x - 1 / (2 * x)) ^ 2 := by
    linarith [sq_nonneg (1 + t / x - 1 / (2 * x) - 1 / 2)]
  have hlin : t + 1 ≤ 2 * x * (t / x + 1 / (2 * x)) := by
    field_simp
    linarith
  rw [abs_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  refine (mul_le_mul hnum (pow_le_pow_left₀ (by positivity) hlin 2)
    (by positivity) (by positivity)).trans_eq ?_
  ring

/-- Uniform bound for all indices, including the reflected side of the peak. -/
theorem amp_bound (hw : Tendsto weight atTop (𝓝 (√(2 * π))))
    (hk : Tendsto kNorm atTop (𝓝 (1 / (8 * π * √π)))) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ,
      |amp x k| * ((k : ℝ) + 1) ^ 2 ≤ K * x ^ 2 := by
  obtain ⟨B, hB, hb⟩ := weight_product_bound hw
  let R := |1 / (8 * π * √π)| + 1
  have hR : 0 < R := by unfold R; positivity
  refine ⟨R * 16 * B, by positivity, ?_⟩
  filter_upwards [hk.abs.eventually (gt_mem_nhds (lt_add_one _)), eventually_ge_atTop (1 : ℝ)]
    with x hkx hx
  intro k
  have hkx' : |kNorm x| ≤ R := le_of_lt hkx
  rw [amp, abs_mul, abs_mul, mul_right_comm, mul_assoc |kNorm x|]
  refine (mul_le_mul (mul_le_mul hkx' (factor_bound x k hx (by positivity))
    (by positivity) hR.le) (hb x k (by positivity) (by positivity))
    (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

end Sun524

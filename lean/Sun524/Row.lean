import Sun524.Majorize
import Sun524.RowIntegral
import Sun524.KLimit
import Sun524.PeakLimit
import Sun524.FAmp
import Sun524.RealStirling
import Sun524.AmpBound

/-! # Limit of the WZ row

A bound for the amplitude with the weight `(k+1)^2` controls the full row.
Near the maximum the index is at least `alpha*x/2`, which gives the uniform
local bound required for the Gaussian limit.
-/

open Filter Topology Real
namespace Sun524

private theorem stirling_estimates
    (h : ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ,
      |amp x k| * ((k:ℝ)+1)^2 ≤ K * x^2) : LocalStirling ∧ GlobalStirling := by
  obtain ⟨K, hK, hb⟩ := h
  have ha := alpha_pos
  constructor
  · refine ⟨alpha / 2, K / (alpha/2)^2, amp, by positivity, by positivity, ?_,
      amp_limit weight_limit_top⟩
    filter_upwards [eventually_ge_atTop 2, hb] with x hx hbound
    intro k hk
    refine ⟨F_amp x hx k, ?_⟩
    have hx' : 0 < x := by linarith
    have hk' : alpha / 2 * x ≤ (k:ℝ) + 1 := by
      have hlow : alpha / 2 < (k:ℝ) / x := by linarith [(abs_lt.mp hk).1]
      linarith [(lt_div_iff₀ hx').mp hlow]
    have hsq := pow_le_pow_left₀ (by positivity) hk' 2
    have hle := (mul_le_mul_of_nonneg_left hsq (abs_nonneg (amp x k))).trans (hbound k)
    rw [mul_pow, ← mul_assoc] at hle
    exact (le_div_iff₀ (by positivity)).mpr (le_of_mul_le_mul_right hle (by positivity))
  · refine ⟨K, hK, ?_⟩
    filter_upwards [eventually_ge_atTop 2, hb] with x hx hbound
    intro k
    rw [F_amp x hx k, abs_mul, abs_of_pos (exp_pos _), mul_assoc, mul_comm (K*x^2)]
    exact mul_le_mul_of_nonneg_left (hbound k) (exp_pos _).le

/-- The limiting row in Section 3, obtained by dominated convergence after
centering at the maximum of the exponential rate. -/
theorem row_limit : RowLimit := by
  obtain ⟨hl, hg⟩ := stirling_estimates (amp_bound weight_limit_top kNorm_limit)
  exact row_limit_of_profile alpha (dominated_profile hl hg) (peak_limit hl)

end Sun524

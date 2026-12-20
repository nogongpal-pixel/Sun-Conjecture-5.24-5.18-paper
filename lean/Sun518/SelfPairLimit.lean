import Sun518.SelfPair

/-! # Leading term of the self-pairing on a ray

The common corner contributes the quadratic term. The two remaining
tails are uniformly bounded by the same geometric series. -/

noncomputable section
open Filter Topology
namespace Sun518

private theorem scaled_tail (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun x : ℝ => x * ∑' n : ℕ, w (b*x) u (n+1)/(a*x+b*x+n+1))
      (𝓝[>] 0) (𝓝 0) := by
  have hu : 0 < u := by norm_num [u]
  have hu' : u < 1 := by norm_num [u]
  have hg : Summable (fun n : ℕ => u^(n+1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hu.le hu')
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h := hx.mul_const (∑' n : ℕ, u^(n+1))
  rw [zero_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    exact mul_nonneg hx'.le (tsum_nonneg fun n =>
      div_nonneg (w_u_nonneg _ (by positivity) _) (by positivity))
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    have h₀ (n : ℕ) : 0 ≤ w (b*x) u (n+1)/(a*x+b*x+n+1) :=
      div_nonneg (w_u_nonneg _ (by positivity) _) (by positivity)
    have h₁ (n : ℕ) : w (b*x) u (n+1)/(a*x+b*x+n+1) ≤ u^(n+1) := by
      refine (div_le_self (w_u_nonneg _ (by positivity) _)
        (le_add_of_nonneg_left (by positivity))).trans ?_
      rw [w, Real.rpow_add hu, Real.rpow_natCast]
      exact (mul_le_of_le_one_left (by positivity) (b_le_one _ (by positivity) _)).trans
        (mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hu.le hu'.le (by positivity)))
    exact mul_le_mul_of_nonneg_left
      ((Summable.of_nonneg_of_le h₀ h₁ hg).tsum_le_tsum h₁ hg) hx'.le

theorem self_pair_limit (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun x : ℝ => selfForm (mom (a*x)) (mom (b*x)) / x^2)
      (𝓝[>] 0) (𝓝 (a^2-a*b+b^2)) := by
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h₀ (c : ℝ) (hc : 0 < c) : Tendsto (fun x => w (c*x) u 0) (𝓝[>] 0) (𝓝 1) := by
    have h := ((hx.const_mul c).mul_const (L u)).rexp
    rw [mul_zero, zero_mul, Real.exp_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    exact (w_zero _ _ (by positivity) (by norm_num [u])).symm
  have h := ((((h₀ a ha).mul (h₀ b hb)).const_mul (a^2-a*b+b^2)).add
    (((h₀ a ha).mul (scaled_tail a b ha hb)).const_mul (a^3))).add
    (((h₀ b hb).mul (scaled_tail b a hb ha)).const_mul (b^3))
  simp only [mul_one, mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  rw [self_pair _ _ (by positivity) (by positivity) (by positivity), add_comm (b*x) (a*x)]
  field_simp
  ring

end Sun518

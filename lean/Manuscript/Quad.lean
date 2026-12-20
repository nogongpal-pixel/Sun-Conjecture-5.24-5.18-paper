import Sun518.Defs

/-! # Uniqueness of quadratic expansions for positive shifts -/

open Filter Topology Asymptotics
namespace Sun518.MS
private theorem leading_zero {f : ℝ → ℝ} {n : ℕ}
    (hf : ContinuousAt f 0)
    (h : (fun t => f t * t^n) =O[𝓝[>] (0:ℝ)] (fun t => t^(n+1))) : f 0 = 0 := by
  have he : f =O[𝓝[>] (0:ℝ)] (fun t => t) := by
    obtain ⟨c,hc⟩ := isBigO_iff.mp h
    apply IsBigO.of_bound c
    filter_upwards [hc, self_mem_nhdsWithin] with t ht ht'
    have hp : 0 < ‖t^n‖ := norm_pos_iff.mpr (pow_ne_zero n (Set.mem_Ioi.mp ht').ne')
    rw [norm_mul, pow_succ', norm_mul, ← mul_assoc, mul_le_mul_iff_left₀ hp] at ht
    exact ht
  exact tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    (he.trans_tendsto (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))


theorem match_quad (a b c a' b' c' : ℝ) (f : ℝ → ℝ)
    (h : (fun t => f t - (a+t*b+t^2*c)) =O[𝓝[>] (0:ℝ)] (fun t => t^3))
    (h' : (fun t => f t - (a'+t*b'+t^2*c')) =O[𝓝[>] (0:ℝ)] (fun t => t^3)) :
    a = a' ∧ b = b' ∧ c = c' := by
  have he := h'.sub h
  have ha := leading_zero (n := 0) (f := fun t => a-a' + t*(b-b') + t^2*(c-c')) (by fun_prop)
    ((he.trans ((isLittleO_pow_pow (by decide : 0+1 < 3)).mono nhdsWithin_le_nhds).isBigO).congr_left
      fun t => by ring)
  simp [sub_eq_zero] at ha
  have hb := leading_zero (n := 1) (f := fun t => b-b' + t*(c-c')) (by fun_prop)
    ((he.trans ((isLittleO_pow_pow (by decide : 1+1 < 3)).mono nhdsWithin_le_nhds).isBigO).congr_left
      fun t => by rw [ha]; ring)
  simp [sub_eq_zero] at hb
  have hc := leading_zero (n := 2) (f := fun _ => c-c') continuousAt_const
    (he.congr_left fun t => by rw [ha, hb]; ring)
  exact ⟨ha, hb, sub_eq_zero.mp hc⟩

theorem exp_quad (a : ℝ) :
    (fun t => Real.exp (t*a) - (1+t*a+t^2*(a^2/2))) =O[𝓝[>] (0:ℝ)] (fun t => t^3) := by
  have hl : Tendsto (fun t => t*a) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using
      ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).mul_const a)
  apply IsBigO.of_bound (|a|^3)
  filter_upwards [hl.abs.eventually (ge_mem_nhds (by simp : |(0:ℝ)| < 1))] with t ht
  have hh := Real.exp_bound ht (by decide : 0 < 3)
  norm_num [Finset.sum_range_succ, Nat.factorial, mul_pow, mul_div_assoc] at hh
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, mul_comm (|a|^3)]
  exact hh.trans (mul_le_of_le_one_right (by positivity) (by norm_num))

end Sun518.MS

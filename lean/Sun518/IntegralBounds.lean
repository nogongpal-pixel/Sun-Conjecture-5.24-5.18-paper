import Sun518.Geometry

/-! # Bounds for the integrals of the upper boundary terms

Integrate the powers of each parameter on its intervals of monotonicity.
The extra factor `1 - p` saves a further factor of `1 / (N + 1)`.
-/

noncomputable section
open Set intervalIntegral
namespace Sun518

theorem lp_cont (h : ℝ) (hh : 64 ≤ h) : ContinuousAt lp h := by
  have : 0 < h := by linarith
  unfold lp
  fun_prop (disch := positivity)

theorem lr_cont (h : ℝ) (hh : 64 ≤ h) : ContinuousAt lr h := by
  have : 0 < h := by linarith
  unfold lr
  fun_prop (disch := positivity)

theorem lp_integrable (a b : ℝ) (ha : 64 ≤ a) (hb : a ≤ b) (N : ℕ) :
    IntervalIntegrable (fun h => |lp h| * (p h)^N) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hb]
  intro h hh
  have h₀ := ha.trans hh.1
  exact ((lp_cont h h₀).abs.mul ((p_deriv h h₀).continuousAt.pow N)).continuousWithinAt

theorem lr_integrable (H : ℝ) (hH : 64 ≤ H) (N : ℕ) :
    IntervalIntegrable (fun h => |lr h| * (r h)^N) MeasureTheory.volume 64 H := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hH]
  intro h hh
  exact ((lr_cont h hh.1).abs.mul ((r_deriv h hh.1).continuousAt.pow N)).continuousWithinAt

private theorem deriv_primitive {q : ℝ → ℝ} {x a : ℝ} (hq : HasDerivAt q (a * q x) x)
    (N : ℕ) (hN : 1 ≤ N) : HasDerivAt (fun h => q h ^ N / (N:ℝ)) (a * q x ^ N) x := by
  have hpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N from hN)
  convert (hq.fun_pow N).div_const (N:ℝ) using 1
  rw [eq_div_iff hpos.ne', show q x ^ N = q x ^ (N-1) * q x by
    rw [← pow_succ, Nat.sub_add_cancel hN]]
  ring

theorem lp_int_eq (H : ℝ) (hH : 512 ≤ H) (N : ℕ) (hN : 1 ≤ N) :
    (∫ h in (64:ℝ)..H, |lp h| * (p h)^N) = 2/(N:ℝ) - p 64^N/N - p H^N/N := by
  have h₀ : (64 : ℝ) ≤ 512 := by norm_num
  have h₁ := lp_integrable 64 512 le_rfl h₀ N
  have h₂ := lp_integrable 512 H h₀ hH N
  have d₁ (h : ℝ) (hh : h ∈ uIcc 64 512) :
      HasDerivAt (fun z => p z ^ N / (N:ℝ)) (|lp h| * p h ^ N) h := by
    rw [uIcc_of_le h₀] at hh
    have hp : 0 < h := lt_of_lt_of_le (by norm_num) hh.1
    have hl : 0 ≤ lp h := div_nonneg (sub_nonneg.mpr hh.2) (by positivity)
    rw [abs_of_nonneg hl]
    exact deriv_primitive (p_deriv h hh.1) N hN
  have d₂ (h : ℝ) (hh : h ∈ uIcc 512 H) :
      HasDerivAt (fun z => -(p z ^ N / (N:ℝ))) (|lp h| * p h ^ N) h := by
    rw [uIcc_of_le hH] at hh
    have hp : 0 < h := lt_of_lt_of_le (by norm_num) hh.1
    have hl : lp h ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh.1) (by positivity)
    rw [abs_of_nonpos hl, neg_mul]
    exact (deriv_primitive (p_deriv h (h₀.trans hh.1)) N hN).neg
  rw [← integral_add_adjacent_intervals h₁ h₂, integral_eq_sub_of_hasDerivAt d₁ h₁,
    integral_eq_sub_of_hasDerivAt d₂ h₂, p512, one_pow]
  ring

theorem lp_int (H : ℝ) (hH : 512 ≤ H) (N : ℕ) (hN : 1 ≤ N) :
    (∫ h in (64:ℝ)..H, |lp h| * (p h)^N) ≤ 2/(N:ℝ) := by
  have := p_pos 64 le_rfl
  have := p_pos H (by linarith)
  rw [lp_int_eq H hH N hN]
  exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))

theorem lr_int (H : ℝ) (hH : 512 ≤ H) (N : ℕ) (hN : 1 ≤ N) :
    (∫ h in (64:ℝ)..H, |lr h| * (r h)^N) ≤ u^N/(N:ℝ) := by
  have h₀ : 64 ≤ H := by linarith
  have d (h : ℝ) (hh : h ∈ uIcc 64 H) :
      HasDerivAt (fun z => -(r z ^ N / (N:ℝ))) (|lr h| * r h ^ N) h := by
    rw [uIcc_of_le h₀] at hh
    rw [abs_of_neg (lr_neg h hh.1), neg_mul]
    exact (deriv_primitive (r_deriv h hh.1) N hN).neg
  rw [integral_eq_sub_of_hasDerivAt d (lr_integrable H h₀ N), r64, sub_neg_eq_add,
    neg_add_eq_sub]
  have := r_pos H h₀
  exact sub_le_self _ (by positivity)

theorem lp_gap_integrable (H : ℝ) (hH : 64 ≤ H) (N : ℕ) :
    IntervalIntegrable (fun h => |lp h| * p h ^ N * (1-p h)) MeasureTheory.volume 64 H := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hH]
  intro h hh
  have hp := (p_deriv h hh.1).continuousAt
  exact (((lp_cont h hh.1).abs.mul (hp.pow N)).mul
    (continuousAt_const.sub hp)).continuousWithinAt

theorem lp_int_gap (H : ℝ) (hH : 512 ≤ H) (N : ℕ) (hN : 1 ≤ N) :
    (∫ h in (64:ℝ)..H, |lp h| * (p h)^N * (1-p h)) ≤ 2/((N:ℝ)*(N+1)) := by
  have h₀ : 64 ≤ H := by linarith
  have hpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N from hN)
  have hmono (h : ℝ) (hh : 64 ≤ h) : p h ^ (N+1) / ((N:ℝ)+1) ≤ p h ^ N / (N:ℝ) := by
    have hp := p_pos h hh
    have hle : p h ^ (N+1) ≤ p h ^ N := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (by positivity) (p_le_one h hh)
    exact div_le_div₀ (by positivity) hle hpos (by linarith)
  have he (h : ℝ) : |lp h| * p h^N * (1-p h) =
      |lp h| * p h^N - |lp h| * p h^(N+1) := by rw [pow_succ]; ring
  simp only [he]
  rw [integral_sub (lp_integrable 64 H le_rfl h₀ N) (lp_integrable 64 H le_rfl h₀ (N+1)),
    lp_int_eq H hH N hN, lp_int_eq H hH (N+1) (by omega), Nat.cast_add, Nat.cast_one,
    show 2/((N:ℝ)*(N+1)) = 2/(N:ℝ) - 2/((N:ℝ)+1) by field_simp; ring]
  linarith [hmono 64 le_rfl, hmono H h₀]

end Sun518

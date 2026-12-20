import Sun518.IntegralBounds
import Sun518.Beta

/-! # The upper edge of a truncated triangle

The first parameter is uniformly below one. A single factor of its
`N`-th power suffices to absorb the length of the upper edge.
-/

noncomputable section
open Set Filter Topology intervalIntegral Finset
namespace Sun518

theorem weight_le_pow {t q : ℝ} (ht : 0 ≤ t) (hq : 0 < q) (hq' : q ≤ 1) (n : ℕ) :
    w t q n ≤ q^n := by
  rw [w, ← Real.rpow_natCast]
  exact (mul_le_of_le_one_left (by positivity) (b_le_one t ht n)).trans
    (Real.rpow_le_rpow_of_exponent_ge hq hq' (le_add_of_nonneg_right ht))

theorem weight_pos {t q : ℝ} (ht : 0 ≤ t) (hq : 0 < q) (n : ℕ) :
    0 < w t q n := mul_pos (b_pos t ht n) (Real.rpow_pos_of_pos hq _)

theorem weight_sum_le {t q : ℝ} (ht : 0 ≤ t) (hq : 0 < q) (hq' : q ≤ 1) (N : ℕ) :
    (∑ n ∈ range N, w t q n) ≤ N := by
  simpa using sum_le_card_nsmul (range N) (w t q) 1 (fun n _ =>
    (weight_le_pow ht hq hq' n).trans (pow_le_one₀ hq.le hq'))

theorem weight_continuousAt {q : ℝ → ℝ} {h : ℝ} (hq : 0 < q h)
    (hc : ContinuousAt q h) (t : ℝ) (n : ℕ) :
    ContinuousAt (fun z => w t (q z) n) h :=
  continuousAt_const.mul (hc.rpow_const (.inl hq.ne'))

theorem weight_sum_continuousAt {q : ℝ → ℝ} {h : ℝ} (hq : 0 < q h)
    (hc : ContinuousAt q h) (t : ℝ) (N : ℕ) :
    ContinuousAt (fun z => ∑ n ∈ range N, w t (q z) n) h :=
  tendsto_finset_sum (f := fun n z => w t (q z) n) (range N)
    (fun n _ => (weight_continuousAt hq hc t n).tendsto)

theorem top_integrable (s t H : ℝ) (hH : 64 ≤ H) (N : ℕ) :
    IntervalIntegrable (fun h => 4*lr h/M h * ((N:ℝ)+s)^3 * w s (r h) N *
      (∑ n ∈ range N, w t (p h) n)) MeasureTheory.volume 64 H := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hH]
  intro h hh
  have hm : ContinuousAt (fun z => 4 * lr z / M z) h := (continuousAt_const.mul (lr_cont h hh.1)).div
    (M_deriv h hh.1).continuousAt (M_pos h hh.1).ne'
  have hr := weight_continuousAt (r_pos h hh.1) (r_deriv h hh.1).continuousAt s N
  have hp := weight_sum_continuousAt (p_pos h hh.1) (p_deriv h hh.1).continuousAt t N
  exact (((hm.mul continuousAt_const).mul hr).mul hp).continuousWithinAt

theorem top_int (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (H : ℝ) (hH : 512 ≤ H)
    (N : ℕ) (hN : 1 ≤ N) :
    |∫ h in (64:ℝ)..H, 4*lr h/M h * ((N:ℝ)+s)^3 * w s (r h) N *
      (∑ n ∈ range N, w t (p h) n)| ≤ 4 * ((N:ℝ)+s)^3 * u^N := by
  have h₀ : 64 ≤ H := by linarith
  have hpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N from hN)
  apply (abs_integral_le_integral_abs h₀).trans
  refine (integral_mono_on h₀ (top_integrable s t H h₀ N).abs
    ((lr_integrable H h₀ N).const_mul (4*((N:ℝ)+s)^3*N)) ?_).trans ?_
  · intro h hh
    have hr := r_pos h hh.1
    have hp := p_pos h hh.1
    have hw := weight_pos hs hr N
    have hsum := sum_nonneg (s := range N) (fun n _ => (weight_pos ht hp n).le)
    have hlu : r h ≤ 1 := (r_le_u h hh.1).trans (by norm_num [u])
    simp only [abs_mul, abs_div, abs_of_pos (M_pos h hh.1),
      abs_of_pos hw, abs_of_nonneg hsum, abs_of_pos (by norm_num : (0:ℝ) < 4),
      abs_of_pos (by positivity : 0 < ((N:ℝ)+s)^3)]
    calc
      _ ≤ 4 * |lr h| * ((N:ℝ)+s)^3 * (r h)^N * N := by
        have h₁ := div_le_self (by positivity : 0 ≤ 4 * |lr h|) (one_le_M h hh.1)
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right h₁ (by positivity))
          (weight_le_pow hs hr hlu N) hw.le (by positivity))
          (weight_sum_le ht hp (p_le_one h hh.1) N) hsum (by positivity)
      _ = _ := by ring
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (lr_int H hH N hN) (by positivity) ).trans_eq ?_
    field_simp

theorem top_bound_tendsto (s : ℝ) :
    Tendsto (fun N : ℕ => 4 * ((N:ℝ)+s)^3 * u^N) atTop (𝓝 0) := by
  have ht (k : ℕ) := tendsto_pow_const_mul_const_pow_of_lt_one k
    (by norm_num [u] : 0 ≤ u) (by norm_num [u])
  have hz := ((((ht 3).add ((ht 2).const_mul (3*s))).add
    ((ht 1).const_mul (3*s^2))).add ((ht 0).const_mul (s^3))).const_mul 4
  simp only [mul_zero, add_zero] at hz
  exact hz.congr (fun n => by ring)

end Sun518

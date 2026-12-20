import Sun524.Shifts
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Two elementary series from the initial row

The first evaluation gives `J 0` directly. The second concerns the series
obtained after summation by parts in the formula for the first derivative.
-/

noncomputable section
open Filter Topology Finset

namespace Sun524

theorem two_mul_sub_one_ne (k : ℕ) : 2 * (k : ℝ) - 1 ≠ 0 := by
  cases k with
  | zero => norm_num
  | succ k => rw [Nat.cast_succ]; linarith [show 0 ≤ (k : ℝ) by positivity]

private theorem half_pos (k : ℕ) : 0 < poch (1/2) k :=
  Finset.prod_pos fun _ _ => by positivity

theorem W_zero_left (k : ℕ) : W 0 k = 1 / (4 * (k : ℝ)^2 - 1)^2 := by
  have h := two_mul_sub_one_ne k
  have hp := half_pos k
  have hneg := poch_down (-(1/2)) k (by intro e; apply h; linarith)
  rw [show -(1/2:ℝ) + 1 = 1/2 by norm_num] at hneg
  have hpos := poch_up (1/2) k (by norm_num)
  rw [add_comm (1/2:ℝ) 1] at hpos
  unfold W
  simp only [sub_zero, mul_zero, add_zero, zero_add, zero_sub]
  rw [div_self (half_pos (2*k)).ne', one_mul, hneg, hpos,
    show -(1/2) + (k : ℝ) = (2*k-1) / 2 by ring,
    show 4 * (k : ℝ)^2 - 1 = (2*k-1)*(2*k+1) by ring]
  field_simp
  ring

def initialTail (k : ℕ) : ℝ := (1/4) * (1 / (2*(k:ℝ)-1)^2)

theorem initialTail_diff (k : ℕ) :
    initialTail k - initialTail (k+1) = 2*(k:ℝ)*W 0 k := by
  have h := two_mul_sub_one_ne k
  unfold initialTail
  rw [W_zero_left, Nat.cast_add, Nat.cast_one,
    show 2 * ((k:ℝ)+1) - 1 = 2*k+1 by ring,
    show 4 * (k : ℝ)^2 - 1 = (2*k-1)*(2*k+1) by ring]
  field_simp
  ring

theorem J_zero_hasSum : HasSum (fun k : ℕ => 2*(k:ℝ)*W 0 k) (1/4) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun k => by rw [W_zero_left]; positivity) _).2
  have ht : Tendsto (fun n : ℕ => 2*(n:ℝ)-1) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ)
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have htail : Tendsto initialTail atTop (𝓝 0) := by
    unfold initialTail
    simpa [Function.comp_def, one_div, inv_pow] using
      (((tendsto_inv_atTop_zero.comp ht).pow 2).const_mul ((4:ℝ)⁻¹))
  simp_rw [← initialTail_diff, Finset.sum_range_sub']
  simpa [show initialTail 0 = 1/4 by norm_num [initialTail]] using
    (tendsto_const_nhds (x := initialTail 0)).sub htail

theorem J_zero : J 0 = 1/4 := by
  simpa [J] using J_zero_hasSum.tsum_eq

/-- The odd terms give seven eighths of the full cubic sum. -/
theorem odd_cubes :
    HasSum (fun k : ℕ => 1 / (2*(k:ℝ)+1)^3) (7/8 * zeta3) := by
  let f (n : ℕ) : ℝ := 1 / (n:ℝ)^3
  have hs : Summable f := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)
  have hall : HasSum f zeta3 := by
    have h := hs.hasSum
    rw [hs.tsum_eq_zero_add] at h
    simpa [zeta3, f] using h
  have he : HasSum (fun k => f (2*k)) (1/8 * zeta3) := by
    apply (hall.mul_left (1/8)).congr_fun
    intro k
    simp only [f, Nat.cast_mul, Nat.cast_ofNat, mul_pow, one_div, mul_inv]
    norm_num
  have ho : Summable (fun k => f (2*k+1)) :=
    hall.summable.comp_injective (i := fun k => 2*k+1) (by intro a b h; dsimp at h; omega)
  have heq := (HasSum.even_add_odd (f := f) he ho.hasSum).unique hall
  have h : ∑' k : ℕ, f (2*k+1) = 7/8 * zeta3 := by linarith
  rw [← h]
  apply ho.hasSum.congr_fun
  intro k
  simp [f]

private def oddSum (n : ℕ) : ℝ := ∑ k ∈ range n, 1 / (2*(k:ℝ)+1)

private theorem oddSum_eq (n : ℕ) :
    oddSum n = (harmonic (2*n) : ℝ) - (harmonic n : ℝ) / 2 := by
  induction n with
  | zero => simp [oddSum]
  | succ n ih =>
    unfold oddSum at *
    rw [sum_range_succ, ih, show 2 * (n+1) = 2*n+1+1 by omega,
      harmonic_succ (2*n+1), harmonic_succ (2*n), harmonic_succ n]
    push_cast
    rw [show 2*(n:ℝ)+1+1 = 2*(n+1) by ring, mul_inv]
    simp only [one_div]
    ring

private theorem double_atTop : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
  tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) tendsto_id

theorem harmonic_doubling :
    Tendsto (fun n : ℕ => (harmonic (2*n) : ℝ) - harmonic n) atTop (𝓝 (Real.log 2)) := by
  have h := ((Real.tendsto_harmonic_sub_log.comp double_atTop).sub
    Real.tendsto_harmonic_sub_log).add_const (Real.log 2)
  rw [sub_self, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (Nat.cast_ne_zero.mpr hn)]
  ring

/-- Reverse the sign of the last parenthesis to obtain a nonnegative series. -/
private def oddPart (k : ℕ) : ℝ :=
  let m : ℝ := 2*k+1
  1/(2*m-1) + 1/(2*m+1) - 1/m

private theorem oddPart_sum (n : ℕ) :
    ∑ k ∈ range n, oddPart k = oddSum (2*n) - oddSum n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, show 2 * (n+1) = 2*n+1+1 by omega]
    unfold oddSum oddPart
    rw [sum_range_succ _ (2*n+1), sum_range_succ _ (2*n), sum_range_succ _ n]
    push_cast
    ring

private theorem oddPart_hasSum : HasSum oddPart (Real.log 2 / 2) := by
  have hpos : ∀ k, 0 ≤ oddPart k := by
    intro k
    have h : 0 < 2 * (2*(k:ℝ)+1)-1 := by linarith [show 0 ≤ (k:ℝ) by positivity]
    unfold oddPart
    dsimp only
    field_simp
    linarith
  apply (hasSum_iff_tendsto_nat_of_nonneg hpos _).2
  have h := (harmonic_doubling.comp double_atTop).sub (harmonic_doubling.div_const 2)
  rw [show Real.log 2 - Real.log 2 / 2 = Real.log 2 / 2 by ring] at h
  apply h.congr'
  filter_upwards with n
  simp only [Function.comp_apply, oddPart_sum, oddSum_eq]
  ring

/-- The value of the partial-fraction series in the initial-row correction. -/
theorem J_prime_sum : HasSum (fun k : ℕ =>
    let m : ℝ := 2*k+1
    (1/4:ℝ)*(1/(m-2)^2-1/m^2) + 1/m^3 + 8*(1/m-1/(2*m-1)-1/(2*m+1)))
    (1/4-4*Real.log 2+7/8*zeta3) := by
  have h := (J_zero_hasSum.add odd_cubes).sub (oddPart_hasSum.mul_left 8)
  rw [show 1/4 + 7/8*zeta3 - 8*(Real.log 2 / 2) = 1/4-4*Real.log 2+7/8*zeta3 by ring] at h
  apply h.congr_fun
  intro k
  rw [← initialTail_diff]
  unfold initialTail oddPart
  push_cast
  ring

end Sun524

import Sun524.Initial

/-!
# Differentiating the initial row

Logarithmic differentiation of the finite products determines the derivative
of every term. Finite summation by parts leaves a vanishing boundary term.
The final step takes termwise differentiation as a separate hypothesis.
-/

noncomputable section
open Filter Topology Finset

namespace Sun524

/-- Record a derivative at zero as a multiple of the value there. -/
private def RelDeriv (f : ℝ → ℝ) (a : ℝ) : Prop := HasDerivAt f (a*f 0) 0

private theorem RelDeriv.mul {f g : ℝ → ℝ} {a b : ℝ} (hf : RelDeriv f a)
    (hg : RelDeriv g b) : RelDeriv (fun t => f t * g t) (a+b) := by
  unfold RelDeriv at *
  convert hf.fun_mul hg using 1
  ring

private theorem RelDeriv.div {f g : ℝ → ℝ} {a b : ℝ} (hf : RelDeriv f a)
    (hg : RelDeriv g b) (h : g 0 ≠ 0) : RelDeriv (fun t => f t / g t) (a-b) := by
  unfold RelDeriv at *
  convert hf.fun_div hg h using 1
  field_simp

private theorem RelDeriv.sq {f : ℝ → ℝ} {a : ℝ} (hf : RelDeriv f a) :
    RelDeriv (fun t => f t ^ 2) (a+a) := by
  simpa only [pow_two] using hf.mul hf

private theorem relDeriv_const (b : ℝ) : RelDeriv (fun _ => b) 0 := by
  simpa [RelDeriv] using hasDerivAt_const (0:ℝ) b

private theorem relDeriv_affine (a b : ℝ) (ha : a ≠ 0) :
    RelDeriv (fun t => (a+b*t)/2) (b/a) := by
  unfold RelDeriv
  convert (((hasDerivAt_id' (0:ℝ)).const_mul b).const_add a).div_const 2 using 1
  field_simp
  ring

private def increment (k : ℕ) : ℝ :=
  -(8/(4*(k:ℝ)+1)) - 8/(4*(k:ℝ)+3) + 4/(2*(k:ℝ)+1) + 4/(2*(k:ℝ)-1)

private theorem relDeriv_u (k : ℕ) : RelDeriv (fun t => u t k) (increment k) := by
  have hnum := (relDeriv_affine (4*k+1) (-2) (by positivity)).mul
    (relDeriv_affine (4*k+3) (-2) (by positivity))
  have hden := (relDeriv_affine (4*k+1) 6 (by positivity)).mul
    (relDeriv_affine (4*k+3) 6 (by positivity))
  have hfirst := hnum.div hden (by dsimp; positivity)
  have hsecond := ((relDeriv_affine (2*k+1) 2 (by positivity)).mul
    (relDeriv_affine (2*k-1) 2 (two_mul_sub_one_ne k))).div
      (relDeriv_const ((k+1/2)*(k+1+1/2))) (by dsimp; positivity)
  convert hfirst.mul hsecond.sq using 1
  · funext t
    unfold u
    congr 2
    · ring
    · ring
    · congr 1
      ring
  · unfold increment
    ring

private def ell (k : ℕ) : ℝ := ∑ i ∈ range k, increment i

private theorem ell_succ (k : ℕ) : ell (k+1) = increment k + ell k := by
  unfold ell
  rw [sum_range_succ, add_comm]

private theorem relDeriv_W (k : ℕ) : RelDeriv (fun t => W t k) (ell k) := by
  induction k with
  | zero => simpa [W, poch, ell] using relDeriv_const 1
  | succ k ih =>
    rw [ell_succ]
    simpa only [W_succ_all] using (relDeriv_u k).mul ih

private theorem initial_term_deriv (k : ℕ) :
    deriv (fun t : ℝ => (2*k+t)*W t k) 0 =
      W 0 k + ell k * (initialTail k - initialTail (k+1)) := by
  have hw := relDeriv_W k
  unfold RelDeriv at hw
  rw [(((hasDerivAt_id' (0:ℝ)).const_add (2*(k:ℝ))).fun_mul hw).deriv, initialTail_diff]
  ring

private theorem abs_div_le (a b : ℝ) (ha : 0 ≤ a) (hb : 1 ≤ |b|) : |a/b| ≤ a := by
  rw [abs_div, abs_of_nonneg ha]
  exact div_le_self ha hb

private theorem increment_bound (k : ℕ) : |increment k| ≤ 24 := by
  have hk : 0 ≤ (k:ℝ) := by positivity
  have h : 1 ≤ |2*(k:ℝ)-1| := by
    cases k with
    | zero => norm_num
    | succ k => rw [Nat.cast_succ]; linarith [le_abs_self (2*((k:ℝ)+1)-1),
        show 0 ≤ (k:ℝ) by positivity]
  have h₁ := abs_div_le 8 (4*k+1) (by norm_num) (by rw [abs_of_nonneg (by positivity)]; linarith)
  have h₂ := abs_div_le 8 (4*k+3) (by norm_num) (by rw [abs_of_nonneg (by positivity)]; linarith)
  have h₃ := abs_div_le 4 (2*k+1) (by norm_num) (by rw [abs_of_nonneg (by positivity)]; linarith)
  have h₄ := abs_div_le 4 _ (by norm_num) h
  unfold increment
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) h₄).trans ?_
  refine (add_le_add_right (add_le_add (abs_sub _ _) h₃) _).trans ?_
  rw [abs_neg]
  linarith

/-- A linear bound for the logarithmic derivative suffices for the endpoint. -/
private theorem ell_bound (n : ℕ) : |ell n| ≤ 24 * n := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 24 (fun k _ => increment_bound k)).trans ?_
  simp [nsmul_eq_mul, mul_comm]

private theorem boundary_zero :
    Tendsto (fun n : ℕ => ell n * initialTail n) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  have hlim : Tendsto (fun n : ℕ => 6 * (n:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (6:ℝ)
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hx : 0 < 2*(n:ℝ)-1 := by linarith
  have ht : 0 ≤ initialTail n := by unfold initialTail; positivity
  rw [Function.comp_apply, abs_mul, abs_of_nonneg ht]
  calc
    _ ≤ 24 * (2*(n:ℝ)-1) * initialTail n :=
      mul_le_mul_of_nonneg_right ((ell_bound n).trans (by linarith)) ht
    _ = 6 * (2*(n:ℝ)-1)⁻¹ := by unfold initialTail; field_simp; norm_num
    _ ≤ 6 * (n:ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) (by linarith)) (by norm_num)

private def partialFraction (k : ℕ) : ℝ :=
  let m : ℝ := 2*k+1
  (1/4)*(1/(m-2)^2-1/m^2) + 1/m^3 + 8*(1/m-1/(2*m-1)-1/(2*m+1))

private theorem partial_fraction_eq (k : ℕ) :
    W 0 k + increment k * initialTail (k+1) = partialFraction k := by
  have hk := two_mul_sub_one_ne k
  unfold partialFraction increment initialTail
  dsimp only
  rw [W_zero_left, Nat.cast_add, Nat.cast_one,
    show 2*((k:ℝ)+1)-1 = 2*k+1 by ring, show 2*(k:ℝ)+1-2 = 2*k-1 by ring,
    show 2*(2*(k:ℝ)+1)-1 = 4*k+1 by ring, show 2*(2*(k:ℝ)+1)+1 = 4*k+3 by ring,
    show 4*(k:ℝ)^2-1 = (2*k-1)*(2*k+1) by ring]
  field_simp
  ring

private theorem deriv_sub_fraction (k : ℕ) :
    deriv (fun t : ℝ => (2*k+t)*W t k) 0 - partialFraction k =
      ell k * initialTail k - ell (k+1) * initialTail (k+1) := by
  rw [initial_term_deriv, ← partial_fraction_eq, ell_succ]
  ring

/-- Summation by parts identifies the initial derivative from termwise
differentiation. -/
theorem J_prime (h : HasSum (fun k : ℕ => deriv (fun t : ℝ => (2*k+t)*W t k) 0)
    (deriv J 0)) : deriv J 0 = 1/4-4*Real.log 2+7/8*zeta3 := by
  have hs : HasSum partialFraction (1/4-4*Real.log 2+7/8*zeta3) := J_prime_sum
  have hd := (h.sub hs).tendsto_sum_nat
  have hlim : Tendsto (fun n : ℕ => -(ell n * initialTail n)) atTop
      (𝓝 (deriv J 0 - (1/4-4*Real.log 2+7/8*zeta3))) := by
    apply hd.congr'
    filter_upwards with n
    simp_rw [deriv_sub_fraction]
    rw [Finset.sum_range_sub' (fun k => ell k * initialTail k)]
    simp [ell]
  exact sub_eq_zero.mp (tendsto_nhds_unique hlim (by simpa using boundary_zero.neg))

end Sun524

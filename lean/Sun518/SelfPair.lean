import Sun518.Coeff

/-! # The self-pairing from the monomial Green identity

After division by the sum of the exponents the monomial pairing is a
sum of two differences. Both telescope in absolutely summable series.
Separating their common corner leaves two one-dimensional tails. -/

noncomputable section
namespace Sun518

private theorem green_monomial (x y : ℝ) (hxy : 0 < x+y) :
    selfB x y = x^3/(x+y) - u*A x/(x+y+1) + (y^3/(y+x) - u*A y/(y+x+1)) := by
  rw [add_comm y x]
  unfold selfB A
  field_simp
  ring

private theorem moments_prod {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (j k : ℕ) :
    HasSum (fun q : ℕ × ℕ => w s u q.1 * ((q.1:ℝ)+s)^j * (w t u q.2 * ((q.2:ℝ)+t)^k))
      (mom s j * mom t k) := by
  have h₁ : 0 ≤ (fun n : ℕ => w s u n * ((n:ℝ)+s)^j) :=
    fun n => mul_nonneg (w_u_nonneg s hs n) (pow_nonneg (by positivity) _)
  have h₂ : 0 ≤ (fun n : ℕ => w t u n * ((n:ℝ)+t)^k) :=
    fun n => mul_nonneg (w_u_nonneg t ht n) (pow_nonneg (by positivity) _)
  have hsm := summable_mom s hs
  have htm := summable_mom t ht
  have hprod := (hsm j).mul_of_nonneg (htm k) h₁ h₂
  unfold mom
  exact (hsm j).hasSum.mul (htm k).hasSum hprod

private theorem self_sum {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    HasSum (fun q : ℕ × ℕ => w s u q.1 * w t u q.2 * selfB (q.1+s) (q.2+t))
      (selfForm (mom s) (mom t)) := by
  have H := moments_prod hs ht
  have h₂ := (((H 2 0).sub (H 1 1)).add (H 0 2)).mul_left (1-u)
  have h₁ := ((H 1 0).add (H 0 1)).mul_left (u/2)
  have h₀ := (H 0 0).mul_left (5*u/36)
  unfold selfForm
  rw [mul_assoc (5*u/36)]
  refine ((h₂.sub h₁).sub h₀).congr_fun ?_
  intro q
  unfold selfB
  ring

private theorem telescope_second {f : ℕ × ℕ → ℝ} (hf : Summable f) :
    HasSum (fun q : ℕ × ℕ => f q - f (q.1, q.2+1)) (∑' n : ℕ, f (n, 0)) := by
  have hg : Summable (fun q : ℕ × ℕ => f (q.1, q.2+1)) :=
    hf.comp_injective (Function.injective_id.prodMap Nat.succ_injective)
  rw [(hf.sub hg).hasSum_iff, (hf.sub hg).tsum_prod]
  refine tsum_congr fun n => ?_
  rw [(hf.prod_factor n).tsum_sub (hg.prod_factor n), (hf.prod_factor n).tsum_eq_zero_add]
  simp

private def flux (s t : ℝ) (m n : ℕ) : ℝ :=
  w s u m * ((m:ℝ)+s)^3 * w t u n / (((m:ℝ)+s)+(n+t))

private theorem flux_sum {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : 0 < s+t) :
    HasSum (fun q : ℕ × ℕ => flux s t q.2 q.1 - flux s t (q.2+1) q.1)
      (s^3*w s u 0*w t u 0/(s+t) + s^3*w s u 0 * ∑' n : ℕ, w t u (n+1)/(s+t+n+1)) := by
  have hprod := (moments_prod hs ht 3 0).summable.div_const (s+t)
  simp only [pow_zero, mul_one] at hprod
  have hf : Summable (fun q : ℕ × ℕ => flux s t q.1 q.2) := by
    refine Summable.of_nonneg_of_le ?_ ?_ hprod
    · intro q
      have := w_u_nonneg s hs q.1
      have := w_u_nonneg t ht q.2
      unfold flux
      positivity
    · intro q
      apply div_le_div_of_nonneg_left _ hst
      · linarith [Nat.cast_nonneg (α := ℝ) q.1, Nat.cast_nonneg (α := ℝ) q.2]
      · exact mul_nonneg (mul_nonneg (w_u_nonneg s hs _) (by positivity)) (w_u_nonneg t ht _)
  have h := telescope_second hf.prod_symm
  convert h using 1
  change _ = ∑' n : ℕ, flux s t 0 n
  have h0 : Summable (fun n : ℕ => flux s t 0 n) := hf.prod_factor 0
  rw [h0.tsum_eq_zero_add, ← tsum_mul_left]
  congr 1
  · simp [flux]
    ring
  · refine tsum_congr fun n => ?_
    simp only [flux, Nat.cast_zero, Nat.cast_succ]
    ring

private theorem flux_diff {s t : ℝ} (hs : 0 ≤ s) (m n : ℕ) :
    flux s t m n - flux s t (m+1) n =
      w s u m * w t u n * (((m:ℝ)+s)^3/(m+s+(n+t)) - u*A (m+s)/(m+s+(n+t)+1)) := by
  unfold flux
  rw [Nat.cast_succ, add_right_comm (m:ℝ) 1 s, add_right_comm ((m:ℝ)+s) 1,
    mul_comm (w s u (m+1)), ← w_rec _ _ hs (by norm_num [u]) m]
  ring

/-- Exact self-pairing for shifts with positive sum. -/
theorem self_pair (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : 0 < s+t) :
    selfForm (mom s) (mom t) =
      (s^3+t^3)/(s+t) * w s u 0 * w t u 0 +
        s^3 * w s u 0 * (∑' n : ℕ, w t u (n+1)/(s+t+n+1)) +
        t^3 * w t u 0 * (∑' m : ℕ, w s u (m+1)/(s+t+m+1)) := by
  have hx := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr (flux_sum hs ht hst)
  have hy := flux_sum ht hs (by linarith)
  have he := (self_sum hs ht).unique ((hx.add hy).congr_fun (by
    rintro ⟨m,n⟩
    change w s u m * w t u n * selfB (m+s) (n+t) =
      flux s t m n - flux s t (m+1) n + (flux t s n m - flux t s (n+1) m)
    rw [flux_diff hs, flux_diff ht, green_monomial _ _
      (by linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n])]
    ring))
  rw [he, add_comm t s]
  ring

end Sun518

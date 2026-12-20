import Sun524.WZDefs

/-! # Summing the two differences
The order of limits is fixed. The inner limit is taken for each row
separately; the outer telescope is applied only after that.
-/

noncomputable section
open Filter Topology
namespace Sun524

def T (x : ℝ) : ℝ := ∑' k : ℕ, F x k

def R (x : ℝ) : ℝ := T x - C x * N x + B x * M x

def E (t : ℝ) : ℝ := 48 * (C t * N t - B t * M t - B t * H t * J t)

theorem T_factor (t : ℝ) : T t = B t * H t * J t :=
  (tsum_congr (f := F t) (g := fun k : ℕ => B t * H t * ((2*k+t) * W t k))
    (fun k => by unfold F; ring)).trans tsum_mul_left

/-- A telescope with a summable difference, in the order of natural indices. -/
private theorem telescope {a y : ℝ} {f d : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 a)) (hd : HasSum d y)
    (h : ∀ n, d n = f (n+1) - f n) : y = a - f 0 :=
  tendsto_nhds_unique hd.tendsto_sum_nat
    ((hf.sub (tendsto_const_nhds (x := f 0))).congr'
      (Eventually.of_forall fun n => (Finset.sum_range_sub f n).symm.trans
        (Finset.sum_congr rfl fun i _ => (h i).symm)))

theorem row_difference (x : ℝ)
    (hf : Summable (F x)) (hf' : Summable (F (x+1)))
    (hw : ∀ k, F (x+1) k - F x k = G x (k+1) - G x k)
    (h₀ : G x 0 = B (x+1)*M (x+1) - B x*M x - g x/48)
    (hlim : Tendsto (G x) atTop (𝓝 (C (x+1)*N (x+1) - C x*N x - C x*p x/64))) :
    g x/48 - C x*p x/64 = R (x+1) - R x :=
  have h : T (x+1) - T x = C (x+1)*N (x+1) - C x*N x - C x*p x/64 - G x 0 :=
    telescope hlim (hf'.hasSum.sub hf.hasSum) hw
  by unfold R; linarith only [h, h₀]

theorem companion_sum (t : ℝ)
    (ha : Summable (fun n : ℕ => (-1:ℝ)^n * p (n+t) * A (n+t))) :
    HasSum (fun n : ℕ => C (n+t)*p (n+t)) (Real.cos (Real.pi*t) * U t) :=
  (ha.hasSum.mul_left (Real.cos (Real.pi*t))).congr_fun
    (fun n => by rw [C, show Real.pi*((n:ℝ)+t) = Real.pi*t+n*Real.pi by ring,
      Real.cos_add_nat_mul_pi]; ring)

/-- The second, outer, telescope. No interchange of infinite sums is used. -/
theorem reduction (t : ℝ)
    (hs : Summable (fun n : ℕ => g (n+t)))
    (ha : Summable (fun n : ℕ => (-1:ℝ)^n * p (n+t) * A (n+t)))
    (hbm : Tendsto (fun n : ℕ => B (n+t)*M (n+t)) atTop (𝓝 0))
    (hcn : Tendsto (fun n : ℕ => C (n+t)*N (n+t)) atTop (𝓝 0))
    (ht : Tendsto (fun n : ℕ => T (n+t)) atTop (𝓝 (1/(8*Real.pi^2))))
    (hΔ : ∀ n : ℕ, g (n+t)/48 - C (n+t)*p (n+t)/64 = R (n+t+1) - R (n+t)) :
    S t = 6/Real.pi^2 + 3/4*Real.cos (Real.pi*t)*U t + E t :=
  have hr : Tendsto (fun n : ℕ => R (n+t)) atTop (𝓝 (1/(8*Real.pi^2))) :=
    by simpa only [R, sub_zero, add_zero] using (ht.sub hcn).add hbm
  have heq : S t/48 - Real.cos (Real.pi*t)*U t/64 =
      1/(8*Real.pi^2) - R ((0:ℕ)+t) :=
    telescope hr ((hs.hasSum.div_const 48).sub ((companion_sum t ha).div_const 64))
      (fun n => by simpa only [Nat.cast_add, Nat.cast_one, add_right_comm (n:ℝ) 1 t] using hΔ n)
  by
    simp only [Nat.cast_zero, zero_add, R, T_factor, E, div_eq_mul_inv, mul_inv_rev] at heq ⊢
    linarith only [heq]

end Sun524

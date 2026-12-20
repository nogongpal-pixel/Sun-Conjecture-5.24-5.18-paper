import Manuscript.Defs
import Sun518.Beta
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # The shifted Gauss product series and the inhomogeneous equation

Termwise Euler differentiation inserts powers of `n+t`. The coefficient
recurrence then cancels all terms except the first in the differential equation.
-/

noncomputable section
open Real Asymptotics Filter Topology
namespace Sun518.MS

private def term (t : ℝ) (i n : ℕ) (q : ℝ) := w t q n * ((n:ℝ)+t)^i

private theorem term_nonneg (t : ℝ) (ht : 0 < t) (i n : ℕ) (q : ℝ) (hq : 0 < q) :
    0 ≤ term t i n q :=
  mul_nonneg (mul_nonneg (b_pos t ht.le n).le (rpow_nonneg hq.le _)) (by positivity)

private theorem summable_term (t : ℝ) (ht : 0 < t) (j : ℕ) (u : ℝ) (hu : 0 < u) (hu' : u < 1) :
    Summable (fun n => term t j n u) := by
  have hs := (summable_pow_mul_geometric_of_norm_lt_one j
    (r := u) (by rwa [Real.norm_of_nonneg hu.le])).mul_left ((1+t)^j / u)
  refine Summable.of_nonneg_of_le (fun n => term_nonneg t ht j n u hu)
    (fun n => ?_) ((summable_nat_add_iff 1).2 hs)
  have hw : w t u n ≤ u^n := by
    rw [w, Real.rpow_add hu, Real.rpow_natCast]
    exact (mul_le_of_le_one_left (by positivity) (b_le_one t ht.le n)).trans
      (mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one hu.le hu'.le ht.le))
  have hx : (n:ℝ)+t ≤ ((n:ℝ)+1)*(1+t) := by nlinarith [mul_nonneg (Nat.cast_nonneg n) ht.le]
  refine (mul_le_mul hw (pow_le_pow_left₀ (by positivity) hx j)
    (by positivity) (by positivity)).trans_eq ?_
  rw [Nat.cast_succ, pow_succ, mul_pow]
  field_simp

private theorem term_deriv (t : ℝ) (i n : ℕ) (q : ℝ) (hq : 0 < q) :
    HasDerivAt (term t i n) (term t (i+1) n q / q) q := by
  refine (((hasDerivAt_rpow_const (p := (n:ℝ)+t) (Or.inl hq.ne')).const_mul (b t n)).mul_const
    (((n:ℝ)+t)^i)).congr_deriv ?_
  rw [term, w, rpow_sub_one hq.ne', pow_succ]
  ring

private theorem series_deriv (t : ℝ) (ht : 0 < t) (i : ℕ)
    (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
    HasDerivAt (fun x => ∑' n, term t i n x) ((∑' n, term t (i+1) n q) / q) q := by
  obtain ⟨a, ha, haq⟩ := exists_between hq
  obtain ⟨r, hqr, hr⟩ := exists_between hq'
  rw [← tsum_div_const]
  refine hasDerivAt_tsum_of_isPreconnected (g := term t i)
    (g' := fun n x => term t (i+1) n x / x) (t := Set.Ioo a r)
    ((summable_term t ht (i+1) r (hq.trans hqr) hr).div_const a)
    isOpen_Ioo isPreconnected_Ioo (fun n x hx => term_deriv t i n x (ha.trans hx.1))
    ?_ ⟨haq, hqr⟩ (summable_term t ht i q hq hq') ⟨haq, hqr⟩
  intro n y hy
  have hy' := ha.trans hy.1
  rw [Real.norm_of_nonneg (div_nonneg (term_nonneg t ht _ _ _ hy') hy'.le)]
  exact div_le_div₀ (term_nonneg t ht _ _ _ (hq.trans hqr)) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rpow_le_rpow hy'.le hy.2.le (by positivity))
      (b_pos t ht.le n).le) (by positivity)) ha hy.1.le

private theorem F_jet_eq (t : ℝ) (ht : 0 < t) (i : ℕ)
    (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
    theta^[i] (F t) q = ∑' n, term t i n q := by
  induction i generalizing q with
  | zero => simp [F, term]
  | succ i ih =>
    rw [Function.iterate_succ_apply', theta]
    have he : theta^[i] (F t) =ᶠ[𝓝 q] (fun x => ∑' n, term t i n x) := by
      filter_upwards [lt_mem_nhds hq, gt_mem_nhds hq'] with x hx hx' using ih x hx hx'
    rw [he.deriv_eq, (series_deriv t ht i q hq hq').deriv, mul_div_cancel₀ _ hq.ne']

theorem F_regular (t : ℝ) (ht : 0 < t) (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
    Regular (F t) q := by
  intro i _
  exact ((series_deriv t ht i q hq hq').congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds hq, gt_mem_nhds hq'] with x hx hx' using
      F_jet_eq t ht i x hx hx')).differentiableAt

theorem F_jet_u (t : ℝ) (ht : 0 < t) (i : ℕ) (_hi : i ≤ 2) :
    jet (F t) u i = mom t i :=
  F_jet_eq t ht i u (by norm_num [u]) (by norm_num [u])

theorem F_op (t : ℝ) (ht : 0 < t) (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
    op q (jet (F t) q) = t^3 * Real.exp (t*L q) := by
  have hs (i : ℕ) : HasSum (fun n => term t i n q) (jet (F t) q i) := by
    rw [jet, F_jet_eq t ht i q hq hq']
    exact (summable_term t ht i q hq hq').hasSum
  have h₁ := (hasSum_nat_add_iff' 1).2 (hs 3)
  have h₂ := ((hs 3).add ((((hs 2).mul_left (3/2)).add ((hs 1).mul_left (23/36))).add
    ((hs 0).mul_left (5/72)))).mul_left q
  have h₃ := h₁.unique (h₂.congr_fun (by
    intro n
    rw [term, Nat.cast_succ, add_right_comm (n:ℝ) 1 t, mul_comm, ← w_rec t q ht.le hq]
    unfold A term
    ring))
  simp only [Finset.sum_range_one, term, w_zero t q ht.le hq, Nat.cast_zero, zero_add] at h₃
  unfold op
  linear_combination h₃

theorem F_jet_decay (t : ℝ) (ht : 0 < t) (i : ℕ) (_hi : i ≤ 2) :
    (fun q => jet (F t) q i) =O[𝓝[>] (0:ℝ)] (fun q => q^t) := by
  have hu : 0 < u := by norm_num [u]
  have hu' : u < 1 := by norm_num [u]
  refine IsBigO.of_bound ((∑' n, term t i n u) / u^t) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hu)]
    with q hq hq'
  change 0 < q at hq
  rw [jet, F_jet_eq t ht i q hq (hq'.trans hu'), Real.norm_of_nonneg
    (tsum_nonneg fun n => term_nonneg t ht i n q hq), Real.norm_of_nonneg (rpow_nonneg hq.le _),
    ← tsum_div_const, ← tsum_mul_right]
  refine (summable_term t ht i q hq (hq'.trans hu')).tsum_le_tsum (fun n => ?_)
    (((summable_term t ht i u hu hu').div_const _).mul_right _)
  simp only [term, w, rpow_add hq, rpow_add hu, rpow_natCast]
  have hb := b_pos t ht.le n
  field_simp
  exact pow_le_pow_left₀ hq.le hq'.le n

end Sun518.MS

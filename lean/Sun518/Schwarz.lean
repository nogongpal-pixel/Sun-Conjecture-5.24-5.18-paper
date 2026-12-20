import Sun518.Stencil
import Mathlib.Analysis.Complex.Schwarz

/-! # Uniform cancellation estimates via repeated Schwarz bounds -/
noncomputable section
open Filter Topology Asymptotics Metric
namespace Sun518

def Cancels (n : ℕ) (c : Fin 6 → ℝ) : Prop :=
  ∀ k : ℕ, k < n → ∑ i, c i * pt i ^ k = 0

private theorem ds_bound {f : ℂ → ℂ} {K : ℝ} (hK : 0 < K)
    (hd : DifferentiableOn ℂ f (ball 0 (1/16)))
    (hb : ∀ z ∈ ball (0:ℂ) (1/16), ‖f z‖ ≤ K) :
    ∀ z ∈ ball (0:ℂ) (1/16), ‖dslope f 0 z‖ ≤ 48 * K := by
  have hm : Set.MapsTo f (ball 0 (1/16)) (ball (f 0) (3*K)) := by
    intro z hz
    rw [mem_ball, dist_eq_norm]
    linarith [norm_sub_le (f z) (f 0), hb z hz, hb 0 (mem_ball_self (by norm_num))]
  intro z hz
  linarith [Complex.norm_dslope_le_div_of_mapsTo_ball hd hm hz]

theorem proj_bound (n : ℕ) (c : Fin 6 → ℝ) (hc : Cancels n c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℂ → ℂ) (K : ℝ), 0 < K →
      DifferentiableOn ℂ f (ball 0 (1/16)) →
      (∀ z ∈ ball (0:ℂ) (1/16), ‖f z‖ ≤ K) →
      ∀ x : ℝ, 0 < x → x < 1/96 →
        ‖∑ i, (c i : ℂ) * f (pt i * (x:ℂ))‖ ≤ C * K * x^n := by
  induction n generalizing c with
  | zero =>
    refine ⟨(∑ i, |c i|)+1, by positivity, ?_⟩
    intro f K hK hd hb x hx hx'
    rw [pow_zero, mul_one, add_mul, Finset.sum_mul]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans (le_add_of_nonneg_right (by positivity)))
    intro i _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply hb
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hx, abs_of_pos (pt_pos i)]
    nlinarith [pt_le i]
  | succ n ih =>
    have hc' : Cancels n (fun i => c i * pt i) := by
      intro k hk
      simpa only [pow_succ', mul_assoc] using hc (k+1) (by omega)
    obtain ⟨C,hC,h⟩ := ih _ hc'
    refine ⟨C * 48, by positivity, ?_⟩
    intro f K hK hd hb x hx hx'
    have hd' := (Complex.differentiableOn_dslope (ball_mem_nhds (0:ℂ)
      (by norm_num : (0:ℝ) < 1/16))).mpr hd
    have he := h _ _ (by positivity : 0 < 48*K) hd' (ds_bound hK hd hb) x hx hx'
    have h0 : ∑ i, (c i : ℂ) = 0 := by
      exact_mod_cast (show ∑ i, c i = 0 by simpa using hc 0 (by omega))
    have eq : ∑ i, (c i : ℂ) * f (pt i * (x:ℂ)) =
        (x:ℂ) * ∑ i, ((c i * pt i : ℝ) : ℂ) * dslope f 0 (pt i * (x:ℂ)) := by
      conv_lhs => rw [← sub_zero (∑ i, _), ← show (∑ i, (c i : ℂ)) * f 0 = 0 by rw [h0, zero_mul], Finset.sum_mul,
        ← Finset.sum_sub_distrib]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_sub, ← sub_smul_dslope, Complex.ofReal_mul, smul_eq_mul]
      ring
    rw [eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
    exact (mul_le_mul_of_nonneg_left he hx.le).trans (le_of_eq (by ring))

def rays : Filter (ℝ × ℕ × ℝ) := (𝓝[>] (0:ℝ)).curry mesh

def Controlled (R : ℝ → ℝ → ℕ × ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (c : Fin 6 → ℝ), Cancels n c →
    ∀ y : ℝ → ℝ, (∀ᶠ x in 𝓝[>] (0:ℝ), 0 ≤ y x ∧ y x < 1/16) →
      (fun a : ℝ × ℕ × ℝ => proj c (fun s => R s (y a.1) a.2) a.1) =O[rays] (fun a => a.1^n)
end Sun518

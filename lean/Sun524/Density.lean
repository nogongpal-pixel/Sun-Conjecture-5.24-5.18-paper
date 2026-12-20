import Sun524.PolyDefs
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! # Uniqueness from angular Legendre moments
Approximate the continuous difference after composing with arccos.
This avoids dividing by sin at the endpoints.
-/
open Real intervalIntegral
open MeasureTheory (volume)
namespace Sun524

private theorem leg_step (n : ℕ) (x : ℝ) :
    x * leg (n+1) x = (((n:ℝ)+2)/(2*n+3)) * leg (n+2) x +
      (((n:ℝ)+1)/(2*n+3)) * leg n x := by
  rw [leg.eq_3]
  field_simp
  ring

variable {f : ℝ → ℝ}

private theorem power_zero (hf : Continuous f) (hc : ∀ n, Continuous (leg n))
    (h : ∀ n, (∫ t in (0:ℝ)..π, f t * leg n (cos t)) = 0)
    (j n : ℕ) :
    (∫ t in (0:ℝ)..π, f t * cos t ^ j * leg n (cos t)) = 0 := by
  induction j generalizing n with
  | zero => simpa only [pow_zero, mul_one] using h n
  | succ j ih =>
    cases n with
    | zero => simpa only [leg, pow_succ, mul_one, mul_assoc] using ih 1
    | succ n =>
      let c : ℝ := (n+2:ℝ)/(2*n+3)
      let d : ℝ := (n+1:ℝ)/(2*n+3)
      have hi (b : ℝ) (m : ℕ) :
          IntervalIntegrable (fun t => b * (f t * cos t ^ j * leg m (cos t))) volume 0 π :=
        (continuous_const.mul ((hf.mul (continuous_cos.pow j)).mul
          ((hc m).comp continuous_cos))).intervalIntegrable _ _
      calc
        _ = ∫ t in (0:ℝ)..π, c * (f t * cos t ^ j * leg (n+2) (cos t)) +
            d * (f t * cos t ^ j * leg n (cos t)) :=
          integral_congr fun t _ => by
            simp only [pow_succ, mul_assoc, leg_step, c, d]
            ring
        _ = 0 := by rw [integral_add (hi c _) (hi d _), integral_const_mul, integral_const_mul,
          ih, ih, mul_zero, mul_zero, zero_add]

private theorem poly_zero (hf : Continuous f) (hc : ∀ n, Continuous (leg n))
    (h : ∀ n, (∫ t in (0:ℝ)..π, f t * leg n (cos t)) = 0)
    (p : Polynomial ℝ) :
    (∫ t in (0:ℝ)..π, f t * p.eval (cos t)) = 0 :=
  have hi (q : Polynomial ℝ) :
      IntervalIntegrable (fun t => f t * q.eval (cos t)) volume 0 π :=
    (hf.mul (q.continuous.comp continuous_cos)).intervalIntegrable _ _
  Polynomial.induction_on' p
    (fun a b ha hb => by simp only [Polynomial.eval_add, mul_add, integral_add (hi a) (hi b),
      ha, hb, zero_add])
    (fun n a =>
      have hn : (∫ t in (0:ℝ)..π, f t * cos t ^ n) = 0 :=
        by simpa only [leg, mul_one] using power_zero hf hc h n 0
      by simp only [Polynomial.eval_monomial, mul_left_comm (f _) a, integral_const_mul, hn, mul_zero])


/-- Continuous functions on the angle interval are determined by their
integrals against all the Legendre polynomials of the cosine. -/
theorem angular_zero (hf : Continuous f) (hc : ∀ n, Continuous (leg n))
    (h : ∀ n, (∫ t in (0:ℝ)..π, f t * leg n (cos t)) = 0)
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) π) : f x = 0 :=
  Classical.byContradiction fun hne =>
    have hpos : 0 < ∫ t in (0:ℝ)..π, f t * f t :=
      integral_pos pi_pos (hf.mul hf).continuousOn (fun _ _ => mul_self_nonneg _)
        ⟨x,hx,mul_self_pos.mpr hne⟩
    let ⟨ε,he,hlt⟩ := exists_pos_mul_lt hpos (∫ t in (0:ℝ)..π, |f t|)
    let ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 (f ∘ arccos)
      (hf.comp continuous_arccos).continuousOn ε he
    have hpc : Continuous (fun t => f t * p.eval (cos t)) := hf.mul (p.continuous.comp continuous_cos)
    have hbound (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) π) :
        f t * f t - f t * p.eval (cos t) ≤ |f t| * ε :=
      have ha : |f t - p.eval (cos t)| ≤ ε := by
        simpa only [Function.comp_apply, arccos_cos ht.1 ht.2, abs_sub_comm (f t)]
          using (hp (cos t) ⟨neg_one_le_cos t, cos_le_one t⟩).le
      calc
        _ = f t * (f t - p.eval (cos t)) := (mul_sub _ _ _).symm
        _ ≤ _ := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg _))
    have hb := integral_mono_on pi_pos.le (((hf.mul hf).sub hpc).intervalIntegrable _ _)
      ((hf.abs.mul (continuous_const (y := ε))).intervalIntegrable _ _ (μ := volume)) hbound
    not_le_of_gt hlt (by
      simpa only [integral_sub ((hf.mul hf).intervalIntegrable _ _)
        (hpc.intervalIntegrable _ _), Function.comp_apply, poly_zero hf hc h p, sub_zero, integral_mul_const] using hb)

end Sun524

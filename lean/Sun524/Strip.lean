import Sun524.PositiveBound
import Sun524.NegativeBound
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # Normal convergence of both halves of the bilateral series -/
open Filter Topology
namespace Sun524

private theorem half_diff (f : ℂ → ℕ → ℂ)
    (hd : ∀ k : ℕ, ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ (fun w => f w k) z)
    (hb : ∀ a : ℝ, 0 < a → a < 1 → ∃ (M : ℕ → ℝ) (N : ℕ), Summable M ∧
      ∀ (k : ℕ) (w : ℂ), a ≤ w.re → w.re ≤ 3 →
        ‖f w k‖ ≤ M k * (1+|w.im|)^N * Real.exp (2*Real.pi*|w.im|))
    (z : ℂ) (h₀ : 0 < z.re) (h₃ : z.re < 3) :
    DifferentiableAt ℂ (fun w => ∑' k : ℕ, f w k) z :=
  let ⟨a,ha,haz⟩ := exists_between (lt_min h₀ zero_lt_one)
  let ⟨M,N,hs,hm⟩ := hb a ha (lt_min_iff.mp haz).2
  let G (w : ℂ) := (1+|w.im|)^N * Real.exp (2*Real.pi*|w.im|)
  let U := {w : ℂ | a < w.re ∧ w.re < 3 ∧ G w < G z + 1}
  have hc : Continuous G := by unfold G; fun_prop
  have hu : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter (isOpen_lt hc continuous_const))
  have hz : z ∈ U := ⟨(lt_min_iff.mp haz).1,h₃,lt_add_one _⟩
  have hbound (k : ℕ) (w : ℂ) (hw : w ∈ U) :
      ‖f w k‖ ≤ |M k| * (G z + 1) :=
    calc
      _ ≤ M k * G w := by simpa only [G, mul_assoc] using hm k w hw.1.le hw.2.1.le
      _ ≤ _ := mul_le_mul (le_abs_self _) hw.2.2.le (by unfold G; positivity) (abs_nonneg _)
  have hdiff (k : ℕ) : DifferentiableOn ℂ (fun w => f w k) U :=
    fun w hw => (hd k w (ha.trans hw.1)).differentiableWithinAt
  have hunif := tendstoUniformlyOn_tsum (f := fun k w => f w k) (s := U)
    (hs.abs.mul_right (G z + 1)) hbound
  (hunif.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun _ => DifferentiableOn.fun_sum (fun k _ => hdiff k)) hu
    ).differentiableAt (hu.mem_nhds hz)

theorem bilateral_diff (z : ℂ) (hz : 0 < z.re) (hz' : z.re < 3) :
    DifferentiableAt ℂ bilateral z :=
  (Ac_diff z hz).fun_mul ((half_diff vp vp_diff vp_bound z hz hz').fun_add
    (half_diff vn vn_diff vn_bound z hz hz'))

end Sun524

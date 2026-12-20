import Sun518.Defs
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv

/-! # Normal convergence and differentiation of the translated series

On an open complex disc, locally uniform convergence passes to derivatives of
every order. Taking real parts then gives unconditional convergence of the real
derivative sums, including the five sums in Sun's conjecture.
-/

namespace Sun518

open Filter
open scoped Topology

/-- Each differentiation preserves locally uniform convergence. Using arbitrary
finite subsets as indices gives a `HasSum` statement in every order. -/
theorem hasSum_iterated {U : Set ℂ} (hU : IsOpen U)
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (hc : TendstoLocallyUniformlyOn
      (fun s : Finset ℕ => fun z => ∑ n ∈ s, F n z) f atTop U)
    {z : ℂ} (hz : z ∈ U) (j : ℕ) :
    HasSum (fun n => iteratedDeriv j (F n) z) (iteratedDeriv j f z) := by
  induction j generalizing F f with
  | zero =>
      simp only [iteratedDeriv_zero]
      exact hc.tendsto_at hz
  | succ j ih =>
      simp only [iteratedDeriv_succ']
      apply ih (F := fun n => deriv (F n)) (f := deriv f) (fun n => (hF n).deriv hU)
      refine (hc.deriv (Eventually.of_forall fun s =>
        DifferentiableOn.fun_sum fun n _ => hF n) hU).congr ?_
      intro s w hw
      exact deriv_fun_sum fun n _ => (hF n).differentiableAt (hU.mem_nhds hw)

/-- Restricting a holomorphic function to the real axis and taking real parts
commutes with iterated differentiation at zero. -/
theorem iterated_re {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (j : ℕ) :
    iteratedDeriv j (fun x : ℝ => (f x).re) 0 = (iteratedDeriv j f 0).re := by
  induction j generalizing f with
  | zero => simp
  | succ j ih =>
      rw [iteratedDeriv_succ', iteratedDeriv_succ', ← ih hf.deriv]
      apply Filter.EventuallyEq.iteratedDeriv_eq
      have ha : AnalyticAt ℂ f ↑(0 : ℝ) := by simpa only [Complex.ofReal_zero] using hf
      have he : ∀ᶠ x : ℝ in 𝓝 0, AnalyticAt ℂ f ↑x :=
        Complex.continuous_ofReal.continuousAt.tendsto.eventually ha.eventually_analyticAt
      filter_upwards [he] with x hx
      exact hx.differentiableAt.hasDerivAt.real_of_complex.deriv

private def disc : Set ℂ := {z | ‖z‖ < 1 / 12}

private theorem open_disc : IsOpen disc := isOpen_lt continuous_norm continuous_const

private theorem zero_mem_disc : (0 : ℂ) ∈ disc := by norm_num [disc]

variable
    (hd : ∀ (n : ℕ) (z : ℂ), ‖z‖ < 1 / 12 → DifferentiableAt ℂ gc ((n : ℂ) + z))
    (hb : ∃ b : ℕ → ℝ, Summable b ∧
      ∀ (n : ℕ) (z : ℂ), ‖z‖ < 1 / 12 → ‖gc ((n : ℂ) + z)‖ ≤ b n)
    (hr : ∀ x : ℝ, gc (x : ℂ) = (g x : ℂ))

include hd in
private theorem diff_term (n : ℕ) :
    DifferentiableOn ℂ (fun z => gc ((n : ℂ) + z)) disc := by
  intro z hz
  exact ((hd n z hz).comp z (differentiableAt_id.const_add (n : ℂ))).differentiableWithinAt

include hb in
private theorem uniform_sum : TendstoLocallyUniformlyOn
    (fun s : Finset ℕ => fun z : ℂ => ∑ n ∈ s, gc ((n : ℂ) + z)) Sc atTop disc := by
  obtain ⟨b, hs, hle⟩ := hb
  exact (tendstoUniformlyOn_tsum (f := fun (n : ℕ) z => gc ((n : ℂ) + z))
    (s := disc) hs hle).tendstoLocallyUniformlyOn

include hd hb in
/-- The series of complex translates is holomorphic near the origin. -/
theorem analytic : AnalyticAt ℂ Sc 0 := by
  apply DifferentiableOn.analyticAt (s := disc) _ (open_disc.mem_nhds zero_mem_disc)
  exact (uniform_sum hb).differentiableOn (Eventually.of_forall fun s =>
    DifferentiableOn.fun_sum fun n _ => diff_term hd n) open_disc

include hr in
private theorem real_term (n : ℕ) :
    (fun x : ℝ => (gc ((n : ℂ) + x)).re) = fun x => g ((n : ℝ) + x) := by
  funext x
  simpa only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_re] using
    congrArg Complex.re (hr ((n : ℝ) + x))

include hr in
private theorem real_sum : (fun x : ℝ => (Sc x).re) = S := by
  funext x
  have h : Sc x = (S x : ℂ) := by
    unfold Sc S
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun n => by
      simpa only [Complex.ofReal_add, Complex.ofReal_natCast] using hr ((n : ℝ) + x)
  exact congrArg Complex.re h

include hd hb hr

/-- Smoothness at the origin at the order needed for the Taylor calculation. -/
theorem smooth : ContDiffAt ℝ 5 S 0 := by
  have h : ContDiffAt ℂ 5 Sc ↑(0 : ℝ) := by
    rw [Complex.ofReal_zero]
    exact (analytic hd hb).contDiffAt
  rw [← real_sum hr]
  exact h.real_of_complex

/-- The iterated derivatives of the translates sum to the corresponding
derivative of the real series. -/
theorem termwise (j : ℕ) :
    HasSum (fun n : ℕ => iteratedDeriv j g (n : ℝ)) (iteratedDeriv j S 0) := by
  have hc := hasSum_iterated open_disc (diff_term hd) (uniform_sum hb) zero_mem_disc j
  have ht (n : ℕ) :
      (iteratedDeriv j (fun z => gc ((n : ℂ) + z)) 0).re = iteratedDeriv j g (n : ℝ) := by
    have ha := (diff_term hd n).analyticAt (open_disc.mem_nhds zero_mem_disc)
    rw [← iterated_re ha j, real_term hr n, iteratedDeriv_comp_const_add]
    simp only [add_zero]
  simpa only [ht, ← iterated_re (analytic hd hb) j, real_sum hr] using Complex.hasSum_re hc

/-- The real derivative series converge absolutely at every order. -/
theorem absolute_termwise (j : ℕ) :
    Summable (fun n : ℕ => ‖iteratedDeriv j g (n : ℝ)‖) :=
  (termwise hd hb hr j).summable.norm

end Sun518

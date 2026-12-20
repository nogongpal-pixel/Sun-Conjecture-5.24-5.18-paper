import Manuscript.Defs

/-! # Euler derivatives, Green's identity and products of Gauss solutions -/

noncomputable section
open Filter Topology
namespace Sun518.MS

private theorem theta_deriv {f : ℝ → ℝ} {q : ℝ} (hq : 0 < q) (hf : DifferentiableAt ℝ f q) :
    HasDerivAt f (theta f q / q) q :=
  hf.hasDerivAt.congr_deriv (mul_div_cancel_left₀ _ hq.ne').symm

theorem green {f g : ℝ → ℝ} {q : ℝ} (hq : 0 < q) (hf : Regular f q) (hg : Regular g q) :
    HasDerivAt (fun x => pair x (jet f x) (jet g x))
      ((f q * op q (jet g q) + g q * op q (jet f q))/q) q := by
  have d := hasDerivAt_id' q
  have dj {v : ℝ → ℝ} (hv : Regular v q) (i : ℕ) (hi : i ≤ 2) :
      HasDerivAt (fun x => jet v x i) (jet v q (i+1)/q) q := by
    simpa only [jet, Function.iterate_succ_apply'] using theta_deriv hq (hv i hi)
  have dxy (i j : ℕ) (hi : i ≤ 2 := by decide) (hj : j ≤ 2 := by decide) :=
    (dj hf i hi).fun_mul (dj hg j hj)
  refine ((((d.const_sub 1).fun_mul (((dxy 2 0).fun_sub (dxy 1 1)).fun_add
    (dxy 0 2))).fun_sub ((d.div_const 2).fun_mul ((dxy 1 0).fun_add (dxy 0 1)))).fun_sub
      ((((d.const_mul 5).div_const 36).fun_mul (dj hf 0 (by decide))).fun_mul
        (dj hg 0 (by decide)))).congr_deriv ?_
  norm_num [op, jet]
  field_simp
  ring

theorem prod_jet1 {f g : ℝ → ℝ} (a : ℝ) {q : ℝ} (hf : Second f q) (hg : Second g q) :
    jet (fun z => a*f z*g z) q 1 = a*theta f q*g q + a*f q*theta g q := by
  change q * deriv (fun z => a*f z*g z) q = _
  rw [((hf.1.hasDerivAt.const_mul a).fun_mul hg.1.hasDerivAt).deriv]
  unfold theta
  ring

private theorem prod_d1 {f g : ℝ → ℝ} (a : ℝ) {q : ℝ}
    (hf : ∀ᶠ z in 𝓝 q, Second f z) (hg : ∀ᶠ z in 𝓝 q, Second g z) :
    HasDerivAt (theta (fun z => a*f z*g z))
      (a*deriv (theta f) q*g q + a*theta f q*deriv g q +
        (a*deriv f q*theta g q + a*f q*deriv (theta g) q)) q := by
  exact ((((hf.self_of_nhds.2.1.hasDerivAt.const_mul a).fun_mul hg.self_of_nhds.1.hasDerivAt).fun_add
    ((hf.self_of_nhds.1.hasDerivAt.const_mul a).fun_mul hg.self_of_nhds.2.1.hasDerivAt)).congr_of_eventuallyEq
    ((hf.and hg).mono fun _ h => prod_jet1 a h.1 h.2))

theorem prod_jet2 {f g : ℝ → ℝ} (a : ℝ) {q : ℝ}
    (hf : ∀ᶠ z in 𝓝 q, Second f z) (hg : ∀ᶠ z in 𝓝 q, Second g z) :
    jet (fun z => a*f z*g z) q 2 =
      a*theta (theta f) q*g q + 2*a*theta f q*theta g q + a*f q*theta (theta g) q := by
  change q * deriv (theta (fun z => a*f z*g z)) q = _
  rw [(prod_d1 a hf hg).deriv]
  unfold theta
  ring

private def acc (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  (s/2*theta f s + 5*s/144*f s)/(1-s)

private theorem acc_eq {f : ℝ → ℝ} {q : ℝ} (hq : q < 1) (hf : Second f q) :
    theta (theta f) q = acc f q :=
  (eq_div_iff (sub_pos.mpr hq).ne').mpr ((mul_comm _ _).trans hf.2.2)

private theorem acc_deriv {f : ℝ → ℝ} {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hf : ∀ᶠ z in 𝓝 q, Second f z) :
    HasDerivAt (theta (theta f))
      (((1/2*theta f q + q/2*(acc f q/q) + (5/144*f q + 5*q/144*(theta f q/q))) * (1-q) +
        (q/2*theta f q + 5*q/144*f q)) / (1-q)^2) q := by
  have d := hasDerivAt_id' q
  have df := theta_deriv hq hf.self_of_nhds.1
  have df' := theta_deriv hq hf.self_of_nhds.2.1
  rw [acc_eq hq' hf.self_of_nhds] at df'
  have h := (((d.div_const 2).fun_mul df').fun_add
    (((d.const_mul 5).div_const 144).fun_mul df)).fun_div (d.const_sub 1) (sub_pos.mpr hq').ne'
  refine (h.congr_of_eventuallyEq ((hf.and (eventually_lt_nhds hq')).mono
    fun _ hz => acc_eq hz.2 hz.1)).congr_deriv ?_
  ring

/-- Symmetric products of second-order solutions give homogeneous solutions. -/
theorem prod_hom {f g : ℝ → ℝ} (a : ℝ) {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hf : ∀ᶠ z in 𝓝 q, Second f z) (hg : ∀ᶠ z in 𝓝 q, Second g z) :
    Hom (fun z => a*f z*g z) q := by
  have df := theta_deriv hq hf.self_of_nhds.1
  have dg := theta_deriv hq hg.self_of_nhds.1
  have df' := theta_deriv hq hf.self_of_nhds.2.1
  have dg' := theta_deriv hq hg.self_of_nhds.2.1
  have d₂ := ((((acc_deriv hq hq' hf).const_mul a).fun_mul dg).fun_add
    ((df'.const_mul (2*a)).fun_mul dg')).fun_add
    ((df.const_mul a).fun_mul (acc_deriv hq hq' hg))
  have h₂ := d₂.congr_of_eventuallyEq (f₁ := theta (theta (fun z => a*f z*g z)))
    ((hf.eventually_nhds.and hg.eventually_nhds).mono fun _ hz => prod_jet2 a hz.1 hz.2)
  refine ⟨?_, ?_⟩
  · rintro (_|_|_|i) hi <;> first
      | exact ((df.const_mul a).fun_mul dg).differentiableAt
      | exact (prod_d1 a hf hg).differentiableAt
      | exact h₂.differentiableAt
      | omega
  unfold op
  rw [prod_jet2 a hf hg, prod_jet1 a hf.self_of_nhds hg.self_of_nhds]
  rw [show jet (fun z => a*f z*g z) q 3 = q * deriv (theta (theta (fun z => a*f z*g z))) q from rfl,
    h₂.deriv, show jet (fun z => a*f z*g z) q 0 = a*f q*g q from rfl,
    acc_eq hq' hf.self_of_nhds, acc_eq hq' hg.self_of_nhds]
  unfold acc
  have h₁ := (sub_pos.mpr hq').ne'
  field_simp
  ring

end Sun518.MS

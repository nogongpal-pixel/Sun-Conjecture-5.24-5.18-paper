import Manuscript.Defs
import Sun518.Geometry

/-! # The pullback in the parameter h

The first three components are the coefficients of the Euler derivatives
in the transformed variable. The last component is determined by the
pullback identity and checked against the actual derivative of the second. -/

noncomputable section
open Filter Topology Set
namespace Sun518.MS

def pull0 (h : ℝ) (x : ℕ → ℝ) : ℝ := M h * x 0

def pull1 (h : ℝ) (x : ℕ → ℝ) : ℝ :=
  M h * (120*h * x 0 + 2*(h-8)*(h+256) * x 1) / ((h-512)*(h+16))

def pull2 (h : ℝ) (x : ℕ → ℝ) : ℝ :=
  M h * (120*h*(h^3 + 376*h^2 - 53248*h + 2097152) * x 0 +
    48*h*(h+256)*(41*h^2 - 4688*h + 167936) * x 1 +
    4*(h-8)^2*(h+256)^2*(h-512) * x 2) / ((h-512)^3*(h+16)^2)

def pull (h : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => pull0 h x
  | 1 => pull1 h x
  | 2 => pull2 h x
  | _ => (4*lr h/M h * op (r h) x +
      lp h*p h*(3/2*pull2 h x + 23/36*pull1 h x + 5/72*pull0 h x)) / (lp h*(1-p h))

private theorem lp_ne (h : ℝ) (hh : 64 ≤ h) (hne : h ≠ 512) : lp h ≠ 0 := by
  have hp : 0 < h := by linarith
  exact div_ne_zero (sub_ne_zero.mpr (Ne.symm hne)) (by positivity : h*(h+256) ≠ 0)

theorem pull_op (h : ℝ) (hh : 64 ≤ h) (hne : h ≠ 512) (x : ℕ → ℝ) :
    lp h * op (p h) (pull h x) = 4*lr h/M h * op (r h) x := by
  simp only [op, pull]
  field_simp [lp_ne h hh hne, (sub_pos.mpr (p_lt_one h hh hne)).ne']
  ring

private theorem along {f g : ℝ → ℝ} {x c : ℝ} (hf : Regular f (g x))
    (hg : HasDerivAt g (c * g x) x) (i : ℕ) (hi : i ≤ 2) :
    HasDerivAt (fun s => jet f (g s) i) (c * jet f (g x) (i+1)) x := by
  refine ((hf i hi).hasDerivAt.comp x hg).congr_deriv ?_
  simp only [jet, Function.iterate_succ_apply', theta]
  ring

private theorem pull_d0 {f : ℝ → ℝ} {h : ℝ} (hh : 64 ≤ h) (hne : h ≠ 512)
    (hf : Regular f (r h)) :
    HasDerivAt (fun s => pull0 s (jet f (r s))) (lp h * pull1 h (jet f (r h))) h := by
  have hp : 0 < h := by linarith
  refine ((M_deriv h hh).fun_mul (along hf (r_deriv h hh) 0 (by decide))).congr_deriv ?_
  unfold pull1 mu lr lp
  field_simp [sub_ne_zero.mpr hne]
  ring

private theorem scaled {h : ℝ} (hh : 64 ≤ h) {f d : ℝ → ℝ} {n l : ℝ}
    (hf : HasDerivAt f n h) (hd : HasDerivAt d (l * d h) h) (hne : d h ≠ 0) :
    HasDerivAt (fun s => M s * f s / d s) (M h / d h * (n + (mu h - l) * f h)) h := by
  refine (((M_deriv h hh).fun_mul hf).fun_div hd hne).congr_deriv ?_
  field_simp
  ring

private theorem pull_d1 {f : ℝ → ℝ} {h : ℝ} (hh : 64 ≤ h) (hne : h ≠ 512)
    (hf : Regular f (r h)) :
    HasDerivAt (fun s => pull1 s (jet f (r s))) (lp h * pull2 h (jet f (r h))) h := by
  have hp : 0 < h := by linarith
  have hd := sub_ne_zero.mpr hne
  have d := hasDerivAt_id' h
  have dv := along hf (r_deriv h hh)
  have dn := ((d.const_mul 120).fun_mul (dv 0 (by decide))).fun_add
    ((((d.sub_const 8).const_mul 2).fun_mul (d.add_const 256)).fun_mul (dv 1 (by decide)))
  have dd : HasDerivAt (fun s => (s-512)*(s+16))
      ((1/(h-512)+1/(h+16)) * ((h-512)*(h+16))) h := by
    refine ((d.sub_const 512).fun_mul (d.add_const 16)).congr_deriv ?_
    field_simp
  refine (scaled hh dn (l := 1/(h-512)+1/(h+16)) dd (mul_ne_zero hd
    (by positivity : h+16 ≠ 0))).congr_deriv ?_
  unfold pull2 mu lr lp
  field_simp
  ring

private theorem inv_M (h : ℝ) (hh : 64 ≤ h) :
    (M h)⁻¹ = M h * (h+16)/(h+256) := by
  have hp : 0 < h := by linarith
  apply inv_eq_of_mul_eq_one_right
  rw [← mul_div_assoc, ← mul_assoc, ← sq, M_sq h hh]
  field_simp

set_option maxHeartbeats 3000000 in
private theorem pull_d2 {f : ℝ → ℝ} {h : ℝ} (hh : 64 ≤ h) (hne : h ≠ 512)
    (hf : Regular f (r h)) :
    HasDerivAt (fun s => pull2 s (jet f (r s))) (lp h * pull h (jet f (r h)) 3) h := by
  have hp : 0 < h := by linarith
  have hd := sub_ne_zero.mpr hne
  have d := hasDerivAt_id' h
  have dv := along hf (r_deriv h hh)
  have d₀ := ((d.const_mul 120).fun_mul
    ((((d.fun_pow 3).fun_add ((d.fun_pow 2).const_mul 376)).fun_sub
      (d.const_mul 53248)).add_const 2097152)).fun_mul (dv 0 (by decide))
  have d₁ := (((d.const_mul 48).fun_mul (d.add_const 256)).fun_mul
    ((((d.fun_pow 2).const_mul 41).fun_sub (d.const_mul 4688)).add_const 167936)).fun_mul
    (dv 1 (by decide))
  have d₂ := (((((d.sub_const 8).fun_pow 2).const_mul 4).fun_mul
    ((d.add_const 256).fun_pow 2)).fun_mul (d.sub_const 512)).fun_mul (dv 2 (by decide))
  have dn := (d₀.fun_add d₁).fun_add d₂
  have dd : HasDerivAt (fun s => (s-512)^3*(s+16)^2)
      ((3/(h-512)+2/(h+16)) * ((h-512)^3*(h+16)^2)) h := by
    refine (((d.sub_const 512).fun_pow 3).fun_mul ((d.add_const 16).fun_pow 2)).congr_deriv ?_
    field_simp
    ring
  refine (scaled hh dn (l := 3/(h-512)+2/(h+16)) dd
    (mul_ne_zero (pow_ne_zero 3 hd) (by positivity : (h+16)^2 ≠ 0))).congr_deriv ?_
  simp only [pull]
  rw [div_eq_mul_inv _ (M h), inv_M h hh]
  rw [← mul_div_assoc, mul_div_mul_left _ _ (lp_ne h hh hne)]
  rw [eq_div_iff (sub_pos.mpr (p_lt_one h hh hne)).ne']
  unfold pull0 pull1 pull2 op mu lr lp r p
  norm_num
  field_simp
  ring

/-- Parametric Euler derivatives for the pullback on both branches. -/
theorem pull_deriv {f : ℝ → ℝ} {h : ℝ} (hh : 64 ≤ h) (hne : h ≠ 512)
    (hf : Regular f (r h)) (i : ℕ) (hi : i ≤ 2) :
    HasDerivAt (fun s => pull s (jet f (r s)) i) (lp h * pull h (jet f (r h)) (i+1)) h := by
  rcases i with _|_|_|i <;> first
    | exact pull_d0 hh hne hf
    | exact pull_d1 hh hne hf
    | exact pull_d2 hh hne hf
    | omega

/-- The pullback at the common point acts on pairings by the edge form. -/
theorem pull_pair64 (x y : ℕ → ℝ) : pair u (pull 64 x) y = edgeForm x y := by
  simp only [pair, pull, pull0, pull1, pull2, M64, edgeForm, u]
  ring


/-- Equality of the two functions on a right neighborhood identifies all four
components of their jets, even at the left endpoint of a branch. -/
theorem pull_matches {f k : ℝ → ℝ} {h : ℝ} (hh : 64 ≤ h) (hne : h ≠ 512)
    (hf : ∀ᶠ z in 𝓝 (r h), Regular f z) (hk : ∀ᶠ z in 𝓝 (p h), Regular k z)
    (he : ∀ᶠ s in 𝓝[>] h, M s * f (r s) = k (p s)) (i : ℕ) (hi : i ≤ 3) :
    pull h (jet f (r h)) i = jet k (p h) i := by
  have hf' := (r_deriv h hh).continuousAt.tendsto.eventually hf
  have hk' := (p_deriv h hh).continuousAt.tendsto.eventually hk
  suffices hv : ∀ᶠ s in 𝓝[≥] h, pull s (jet f (r s)) i = jet k (p s) i from
    (eventually_nhdsWithin_iff.mp hv).self_of_nhds (le_refl h)
  induction i
  · have hl := (pull_deriv hh hne hf.self_of_nhds 0 (by decide)).continuousAt
    have hr := (along hk.self_of_nhds (p_deriv h hh) 0 (by decide)).continuousAt
    have h₀ := tendsto_nhds_unique
      ((hl.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi h))).congr'
        (show (fun s => pull s (jet f (r s)) 0) =ᶠ[𝓝[>] h] (fun s => jet k (p s) 0) from he))
      (hr.tendsto.mono_left nhdsWithin_le_nhds)
    refine eventually_nhdsWithin_iff.mpr ((eventually_nhdsWithin_iff.mp he).mono ?_)
    exact fun s hs hhs => (le_iff_eq_or_lt.mp (show h ≤ s from hhs)).elim (fun e => by subst s; exact h₀) hs
  rename_i j ih
  have hi' : j ≤ 2 := by omega
  have ih' := (eventually_nhdsWithin_iff.mp (ih (by omega))).eventually_nhds
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [ih', hf', hk', eventually_ne_nhds hne] with s he' hfs hks hne' hs
  have hs' : 64 ≤ s := le_trans hh hs
  have eq : (fun z => pull z (jet f (r z)) j) =ᶠ[𝓝[≥] s] (fun z => jet k (p z) j) :=
    eventually_nhdsWithin_iff.mpr (he'.mono fun z hz hzs => hz (le_trans (show h ≤ s from hs) hzs))
  apply mul_left_cancel₀ (lp_ne s hs' hne')
  exact (uniqueDiffWithinAt_Ici s).eq_deriv _
    (pull_deriv hs' hne' hfs j hi').hasDerivWithinAt
    ((along hks (p_deriv s hs') j hi').hasDerivWithinAt.congr_of_eventuallyEq eq
      (he'.self_of_nhds hs))

/-- Pullback of the third-order equation, written on either branch in the
parameter `h`. -/
theorem pullback {f k : ℝ → ℝ} {h : ℝ} (hh : 64 ≤ h) (hne : h ≠ 512)
    (hf : ∀ᶠ z in 𝓝 (r h), Regular f z) (hk : ∀ᶠ z in 𝓝 (p h), Regular k z)
    (he : ∀ᶠ s in 𝓝[>] h, M s * f (r s) = k (p s)) :
    lp h * op (p h) (jet k (p h)) = 4*lr h/M h * op (r h) (jet f (r h)) := by
  rw [← pull_op h hh hne, op, op]
  simp only [pull_matches hh hne hf hk he 0 (by decide), pull_matches hh hne hf hk he 1 (by decide),
    pull_matches hh hne hf hk he 2 (by decide), pull_matches hh hne hf hk he 3 (by decide)]

/-- Evaluate the pulled-back pairing using just the two-jets at `u`. -/
theorem branch_edge {f k : ℝ → ℝ} (hf : ∀ᶠ z in 𝓝 u, Regular f z)
    (hk : ∀ᶠ z in 𝓝 u, Regular k z)
    (he : ∀ᶠ h in 𝓝[>] 64, M h * f (r h) = k (p h)) (y : ℕ → ℝ) :
    edgeForm (jet f u) y = pair u (jet k u) y := by
  have e := pull_matches (le_refl 64) (by norm_num) (f := f) (k := k)
    (by rw [r64]; exact hf) (by rw [p64]; exact hk) he
  rw [r64, p64] at e
  rw [← pull_pair64, pair, pair, e 0 (by decide), e 1 (by decide), e 2 (by decide)]

end Sun518.MS

import Manuscript.Pullback
import Sun518.KernelDefs

/-! # The pulled Green pairing through the turning point

The weight `weightH` denotes Section 3's W, distinct from the Wronskian
in Section 5. All formulas in ordinary h-derivatives are regular at 512. -/

noncomputable section
open Filter Topology
namespace Sun518.MS

def weightH (h : ℝ) : ℝ := h^2*(h+64)/(h+256)
def weightH' (h : ℝ) : ℝ := 2*h*(h^2+416*h+16384)/(h+256)^2
def lp' (h : ℝ) : ℝ := (h^2-1024*h-131072)/(h^2*(h+256)^2)

theorem weightH_deriv {h : ℝ} (hh : 64 ≤ h) : HasDerivAt weightH (weightH' h) h := by
  have hp : 0 < h := by linarith
  have d := hasDerivAt_id' h
  refine (((d.fun_pow 2).fun_mul (d.add_const 64)).fun_div (d.add_const 256)
    (by dsimp; positivity)).congr_deriv ?_
  unfold weightH'
  ring

theorem lp_deriv {h : ℝ} (hh : 64 ≤ h) : HasDerivAt lp (lp' h) h := by
  have hp : 0 < h := by linarith
  have d := hasDerivAt_id' h
  refine ((d.const_sub 512).fun_div (d.fun_mul (d.add_const 256))
    (by dsimp; positivity)).congr_deriv ?_
  unfold lp'
  field_simp
  ring

theorem weightH_id {h : ℝ} (hh : 64 ≤ h) : weightH h * lp h ^ 2 = 1 - p h := by
  have hp : 0 < h := by linarith
  unfold weightH lp p
  field_simp
  ring

theorem weightH_eq {h : ℝ} (hh : 64 ≤ h) (hne : h ≠ 512) :
    weightH h = (1 - p h) / lp h ^ 2 := by
  have hp : 0 < h := by linarith
  have h₀ : lp h ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm hne)) (by positivity : h*(h+256) ≠ 0)
  exact (eq_div_iff (pow_ne_zero 2 h₀)).mpr (weightH_id hh)

/-- Conversion from Euler jets at `p h` to ordinary jets in `h`. -/
def ordinary (h : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => x 0
  | 1 => lp h * x 1
  | _ => lp' h * x 1 + lp h ^ 2 * x 2

def pairH (h : ℝ) (x y : ℕ → ℝ) : ℝ :=
  weightH h * (x 0*y 2 + y 0*x 2 - x 1*y 1) +
    weightH' h/2 * (x 1*y 0 + x 0*y 1) - 5*p h/36*x 0*y 0

theorem pairH_eq {h : ℝ} (hh : 64 ≤ h) (x y : ℕ → ℝ) :
    pairH h (ordinary h x) (ordinary h y) = pair (p h) x y := by
  have hp : 0 < h := by linarith
  simp only [pairH, ordinary, pair, weightH, weightH', lp, lp', p]
  field_simp
  ring

private theorem composed {g : ℝ → ℝ} {h : ℝ} (hh : 64 ≤ h)
    (hg : Regular g (p h)) (i : ℕ) (hi : i ≤ 2) :
    HasDerivAt (fun s => jet g (p s) i) (lp h * jet g (p h) (i+1)) h := by
  refine ((hg i hi).hasDerivAt.comp h (p_deriv h hh)).congr_deriv ?_
  simp only [jet, Function.iterate_succ_apply', theta]
  ring

theorem ordinary_deriv {g : ℝ → ℝ} {h : ℝ} (hh : 64 ≤ h) (hg : Regular g (p h))
    (i : ℕ) (hi : i ≤ 1) :
    HasDerivAt (fun s => ordinary s (jet g (p s)) i) (ordinary h (jet g (p h)) (i+1)) h := by
  rcases i with _|_|i
  · exact composed hh hg 0 (by decide)
  · refine ((lp_deriv hh).fun_mul (composed hh hg 1 (by decide))).congr_deriv ?_
    simp only [ordinary]
    ring
  omega

set_option maxHeartbeats 1600000 in
/-- The regular polynomial of Section 3 is the pairing on monomial jets,
after removing the common scalar factors. -/
theorem R_pair (h x y : ℝ) (hh : 64 ≤ h) (hne : h ≠ 512) :
    R h x y = pair (p h) (pull h (fun i => x^i)) (fun i => y^i) := by
  have hp : 0 < h := by linarith
  simp only [R, Rnum, pair, p, pull, pull0, pull1, pull2, pow_zero, pow_one]
  field_simp [sub_ne_zero.mpr hne]
  ring

/-- Green's identity when both Euler jets are parametrized by `h`. -/
theorem green_along {h : ℝ} (hh : 64 ≤ h) {x y : ℝ → ℕ → ℝ}
    (hx : ∀ i : ℕ, i ≤ 2 → HasDerivAt (fun s => x s i) (lp h * x h (i+1)) h)
    (hy : ∀ i : ℕ, i ≤ 2 → HasDerivAt (fun s => y s i) (lp h * y h (i+1)) h) :
    HasDerivAt (fun s => pair (p s) (x s) (y s))
      (lp h * (x h 0 * op (p h) (y h) + y h 0 * op (p h) (x h))) h := by
  have d := p_deriv h hh
  have dxy (i j : ℕ) (hi : i ≤ 2 := by decide) (hj : j ≤ 2 := by decide) :=
    (hx i hi).fun_mul (hy j hj)
  refine ((((d.const_sub 1).fun_mul (((dxy 2 0).fun_sub (dxy 1 1)).fun_add
    (dxy 0 2))).fun_sub ((d.div_const 2).fun_mul ((dxy 1 0).fun_add (dxy 0 1)))).fun_sub
      ((((d.const_mul 5).div_const 36).fun_mul (hx 0 (by decide))).fun_mul
        (hy 0 (by decide)))).congr_deriv ?_
  norm_num [op]
  ring

/-- Differential identity for the combined pairing on either branch. -/
theorem pull_pair_deriv {f g : ℝ → ℝ} {h : ℝ} (hh : 64 ≤ h) (hne : h ≠ 512)
    (hf : Regular f (r h)) (hg : Regular g (p h)) :
    HasDerivAt (fun s => pair (p s) (pull s (jet f (r s))) (jet g (p s)))
      (4*lr h/M h * op (r h) (jet f (r h)) * g (p h) +
        M h * lp h * f (r h) * op (p h) (jet g (p h))) h := by
  refine (green_along hh (x := fun s => pull s (jet f (r s))) (y := fun s => jet g (p s))
    (pull_deriv hh hne hf) (composed hh hg)).congr_deriv ?_
  rw [← pull_op h hh hne, show pull h (jet f (r h)) 0 = M h * f (r h) from rfl,
    show jet g (p h) 0 = g (p h) from rfl]
  ring

end Sun518.MS

import Manuscript.PullGreen
import Manuscript.BranchSecond

/-! # Homogeneous solutions from the Gauss products -/

noncomputable section
open Filter Topology Real
namespace Sun518.MS

theorem G_second_near {q : ℝ} (hq : 0 < q) (hq' : q < 1) : ∀ᶠ z in 𝓝 q, Second G z :=
  ((eventually_gt_nhds hq).and (eventually_lt_nhds hq')).mono fun z hz =>
    G_second z hz.1 hz.2

theorem Z_second_near {q : ℝ} (hq : 0 < q) (hq' : q < 1) : ∀ᶠ z in 𝓝 q, Second Z z :=
  ((eventually_gt_nhds hq).and (eventually_lt_nhds hq')).mono fun z hz =>
    Z_second z hz.1 hz.2

theorem phi0_eq : phi 0 = (fun z => 1 * G z * G z) := by
  funext z
  simp [phi, sq]

theorem phi1_eq : phi 1 = (fun z => -2*π * G z * Z z) := rfl

theorem phi2_eq : phi 2 = (fun z => 2*π^2 * Z z * Z z) := by
  funext z
  simp [phi, sq, mul_assoc]

theorem phi_hom (j : ℕ) {q : ℝ} (hq : 0 < q) (hq' : q < 1) : Hom (phi j) q := by
  have hG := G_second_near hq hq'
  have hZ := Z_second_near hq hq'
  rcases j with _|_|j
  · exact phi0_eq.symm ▸ prod_hom 1 hq hq' hG hG
  · exact prod_hom (-2*π) hq hq' hG hZ
  change Hom (phi 2) q
  exact phi2_eq.symm ▸ prod_hom (2*π^2) hq hq' hZ hZ

theorem jet_linear {f g : ℝ → ℝ} (a b : ℝ) {q : ℝ}
    (hf : ∀ᶠ z in 𝓝 q, Regular f z) (hg : ∀ᶠ z in 𝓝 q, Regular g z)
    (i : ℕ) (hi : i ≤ 3) :
    jet (fun z => a*f z + b*g z) q i = a*jet f q i + b*jet g q i := by
  induction i generalizing q
  · rfl
  rename_i i ih
  have h : theta^[i] (fun z => a*f z + b*g z) =ᶠ[𝓝 q]
      (fun z => a*theta^[i] f z + b*theta^[i] g z) :=
    (hf.eventually_nhds.and hg.eventually_nhds).mono fun _ hz => ih hz.1 hz.2 (by omega)
  have d := (((hf.self_of_nhds i (by omega)).hasDerivAt.const_mul a).fun_add
    ((hg.self_of_nhds i (by omega)).hasDerivAt.const_mul b)).congr_of_eventuallyEq h
  simp only [jet, Function.iterate_succ_apply', theta, d.deriv]
  ring

theorem hom_linear {f g : ℝ → ℝ} (a b : ℝ) {q : ℝ}
    (hf : ∀ᶠ z in 𝓝 q, Hom f z) (hg : ∀ᶠ z in 𝓝 q, Hom g z) :
    Hom (fun z => a*f z + b*g z) q := by
  have hf' := hf.mono (fun _ h => h.1)
  have hg' := hg.mono (fun _ h => h.1)
  refine ⟨?_, ?_⟩
  · intro i hi
    have h : theta^[i] (fun z => a*f z + b*g z) =ᶠ[𝓝 q]
        (fun z => a*theta^[i] f z + b*theta^[i] g z) :=
      (hf'.eventually_nhds.and hg'.eventually_nhds).mono fun _ hz =>
        jet_linear a b hz.1 hz.2 i (by omega)
    exact (((hf'.self_of_nhds i hi).hasDerivAt.const_mul a).fun_add
      ((hg'.self_of_nhds i hi).hasDerivAt.const_mul b)).congr_of_eventuallyEq h
      |>.differentiableAt
  have hl := jet_linear a b hf' hg'
  rw [op, hl 0 (by decide), hl 1 (by decide), hl 2 (by decide), hl 3 (by decide)]
  have h₁ := hf.self_of_nhds.2
  have h₂ := hg.self_of_nhds.2
  unfold op at h₁ h₂
  linear_combination a*h₁ + b*h₂

theorem phi_hom_near (j : ℕ) {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    ∀ᶠ z in 𝓝 q, Hom (phi j) z :=
  ((eventually_gt_nhds hq).and (eventually_lt_nhds hq')).mono fun _ h =>
    phi_hom j h.1 h.2

theorem delta_hom {q : ℝ} (hq : 0 < q) (hq' : q < 1) : Hom delta q := by
  convert hom_linear (1/(2*π^2)) (-1) (phi_hom_near 2 hq hq') (phi_hom_near 0 hq hq') using 1
  funext z
  simp only [delta, phi]
  field_simp
  ring

end Sun518.MS

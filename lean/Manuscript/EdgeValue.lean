import Manuscript.Branches
import Manuscript.Matching
import Manuscript.Pullback

/-! # Quadratic boundary identity of Section 6

Apply the lower branch formula to the first argument, one homogeneous
solution at a time. Symmetry of Green's form allows the second argument
to remain the original shifted jet throughout the computation.
-/

noncomputable section
open Real Filter Topology
namespace Sun518.MS

private theorem edge_transform (i j : ℕ) (c : ℝ)
    (he : ∀ h : ℝ, 64 ≤ h → h ≤ 512 → M h * phi i (r h) = c * phi j (p h))
    (y : ℕ → ℝ) : edgeForm (jet (phi i) u) y = c * pair u y (jet (phi j) u) := by
  have hu : 0 < u := by norm_num [u]
  have hu' : u < 1 := by norm_num [u]
  have h (k : ℕ) := phi_hom_near k hu hu'
  have hk : ∀ᶠ z in 𝓝 u, Regular (fun x => c*phi j x + 0*phi j x) z :=
    (h j).eventually_nhds.mono fun z hz => (hom_linear c 0 hz hz).1
  have he' : ∀ᶠ h in 𝓝[>] 64, M h * phi i (r h) = c * phi j (p h) + 0*phi j (p h) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (ge_mem_nhds (by norm_num : (64:ℝ) < 512))] with h hh hh'
    rw [zero_mul, add_zero, he h (Set.mem_Ioi.mp hh).le hh']
  have hr := (h j).mono fun _ hq => hq.1
  rw [branch_edge ((h i).mono fun _ hq => hq.1) hk he', pair, pair,
    jet_linear c 0 hr hr 0 (by decide), jet_linear c 0 hr hr 1 (by decide),
    jet_linear c 0 hr hr 2 (by decide)]
  ring

private theorem edge_linear (x y z w : ℕ → ℝ) (a b c : ℝ)
    (h : ∀ i : ℕ, i ≤ 2 → x i = a * y i + b * z i + c * w i) :
    edgeForm x x = a*edgeForm y x + b*edgeForm z x + c*edgeForm w x := by
  unfold edgeForm
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide)]
  ring

theorem edge_value (t : ℝ) (ht : 0 < t) :
    edge t t / 2 = abg t u 0 ^ 2/(4*π^2) - abg t u 1 ^ 2 + 4*π^2*abg t u 2 ^ 2 := by
  have hu : 0 < u := by norm_num [u]
  have hu' : u < 1 := by norm_num [u]
  have h₀ := edge_transform 0 2 (1/(2*π^2)) (fun h hh h' => by
    rw [(phi_lower h hh h').1, one_div, div_eq_inv_mul])
  have h₁ := edge_transform 1 1 2 (fun h hh h' => (phi_lower h hh h').2.1)
  have h₂ := edge_transform 2 0 (8*π^2) (fun h hh h' => (phi_lower h hh h').2.2)
  have hj : edge t t = edgeForm (jet (F t) u) (jet (F t) u) := by
    unfold edge edgeForm
    rw [F_jet_u t ht 0 (by decide), F_jet_u t ht 1 (by decide), F_jet_u t ht 2 (by decide)]
  rw [hj, edge_linear _ _ _ _ _ _ _ (matched t u ht hu hu'), h₀, h₁, h₂]
  have h := match_pair t u ht hu hu'
  rw [← h 0 (by decide), ← h 1 (by decide), ← h 2 (by decide)]
  simp only [Nat.reduceSub]
  ring

end Sun518.MS

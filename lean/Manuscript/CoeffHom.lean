import Manuscript.LimitHom
import Manuscript.LocalQuad
import Manuscript.Shift
import Manuscript.PullPhi

/-! # Homogeneous equations for the coefficients of the shifted series

Successively take the limit, subtract the constant term and divide by the
shift. At every step the first four Euler derivatives converge locally
uniformly and the forcing term still has a positive power of the shift.
-/

noncomputable section
open Filter Topology Set
namespace Sun518.MS

private abbrev Jets := ℕ → ℝ → ℝ

private def BoundedJets (B : Jets) : Prop :=
  ∀ k : ℕ, k ≤ 3 → ∀ a b : ℝ, 0 < a → a < b → b < 1 →
    ∃ K : ℝ, 0 < K ∧ ∀ q ∈ Icc a b, |B k q| ≤ K

private structure Stage (d : ℕ) (f : ℝ → ℝ → ℝ) (A B C : Jets) : Prop where
  reg : ∀ t : ℝ, 0 < t → ∀ q ∈ Ioo (0:ℝ) 1, Regular (f t) q
  source : ∀ t : ℝ, 0 < t → ∀ q ∈ Ioo (0:ℝ) 1, op q (jet (f t) q) = t^d * Real.exp (t*L q)
  bnd : BoundedJets B
  bnd' : BoundedJets C
  rem : ∀ k : ℕ, k ≤ 3 → ∀ a b : ℝ, 0 < a → a < b → b < 1 →
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 < t → t < 1/16 → ∀ q ∈ Icc a b,
      |jet (f t) q k - (A k q + t*B k q + t^2*C k q)| ≤ K*t^d

private def Coefficient (A : Jets) : Prop :=
  ∀ q ∈ Ioo (0:ℝ) 1, Hom (A 0) q ∧ ∀ k : ℕ, k ≤ 3 → jet (A 0) q k = A k q

variable {d : ℕ} {f : ℝ → ℝ → ℝ} {A B C : Jets}

private theorem Stage.uniform (s : Stage (d+1) f A B C)
    (k : ℕ) (hk : k ≤ 3) (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    TendstoUniformlyOn (fun t q => jet (f t) q k) (A k) (𝓝[>] (0:ℝ)) (Icc a b) := by
  obtain ⟨K, hK, h⟩ := s.rem k hk a b ha hab hb
  obtain ⟨P, hP, hp⟩ := s.bnd k hk a b ha hab hb
  obtain ⟨Q, hQ, hq⟩ := s.bnd' k hk a b ha hab hb
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0:ℝ) < 1/16),
    Ioo_mem_nhdsGT (by positivity : 0 < ε / (K + P + Q))] with t ht hεt
  intro q hmem
  have ht₀ := ht.1
  have ht₁ : t < 1 := by linarith [ht.2]
  have hpow (m : ℕ) : t^(m+1) ≤ t := by
    rw [pow_succ]
    exact mul_le_of_le_one_left ht₀.le (pow_le_one₀ ht₀.le ht₁.le)
  rw [dist_comm, Real.dist_eq]
  have h₁ := (h t ht₀ ht.2 q hmem).trans (mul_le_mul_of_nonneg_left (hpow d) hK.le)
  have h₂ : |t * B k q| ≤ t * P := by
    rw [abs_mul, abs_of_pos ht₀]
    exact mul_le_mul_of_nonneg_left (hp _ hmem) ht₀.le
  have h₃ : |t^2 * C k q| ≤ t * Q := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul (hpow 1) (hq _ hmem) (abs_nonneg _) ht₀.le
  have h₄ := (lt_div_iff₀ (by positivity : 0 < K + P + Q)).mp hεt.2
  rw [abs_le] at h₁ h₂ h₃
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private theorem Stage.forcing (s : Stage (d+1) f A B C)
    (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun t => op q (jet (f t) q)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have he := (h.pow (d+1)).mul (h.mul_const (L q)).rexp
  rw [zero_pow (Nat.succ_ne_zero d), zero_mul] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht using (s.source t ht q hq).symm

private def shiftDown (f : ℝ → ℝ → ℝ) (A : Jets) (t q : ℝ) :=
  (1/t)*f t q + (-1/t)*A 0 q

private theorem Stage.shiftJets (s : Stage (d+1) f A B C) (hA : Coefficient A)
    (t : ℝ) (ht : 0 < t) (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 1) (k : ℕ) (hk : k ≤ 3) :
    jet (shiftDown f A t) q k = (1/t)*jet (f t) q k + (-1/t)*A k q := by
  have hn := Ioo_mem_nhds hq.1 hq.2
  have hf : ∀ᶠ z in 𝓝 q, Regular (f t) z := (eventually_mem_set.mpr hn).mono (s.reg t ht)
  have hg : ∀ᶠ z in 𝓝 q, Regular (A 0) z :=
    (eventually_mem_set.mpr hn).mono fun z hz => (hA z hz).1.1
  exact (jet_linear (1/t) (-1/t) hf hg k hk).trans (by rw [(hA q hq).2 k hk])

private theorem Stage.shiftRegular (s : Stage (d+1) f A B C) (hA : Coefficient A)
    (t : ℝ) (ht : 0 < t) (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 1) :
    Regular (shiftDown f A t) q := by
  intro k hk
  have he : theta^[k] (shiftDown f A t) =ᶠ[𝓝 q]
      (fun z => (1/t)*theta^[k] (f t) z + (-1/t)*theta^[k] (A 0) z) := by
    filter_upwards [Ioo_mem_nhds hq.1 hq.2] with z hz
    change jet (shiftDown f A t) z k = (1/t)*jet (f t) z k + (-1/t)*jet (A 0) z k
    rw [(hA z hz).2 k (by omega), s.shiftJets hA t ht z hz k (by omega)]
  exact ((((s.reg t ht q hq k hk).hasDerivAt.const_mul (1/t)).fun_add
    (((hA q hq).1.1 k hk).hasDerivAt.const_mul (-1/t))).congr_of_eventuallyEq he).differentiableAt

private theorem Stage.shiftSource (s : Stage (d+1) f A B C) (hA : Coefficient A)
    (t : ℝ) (ht : 0 < t) (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 1) :
    op q (jet (shiftDown f A t) q) = t^d * Real.exp (t*L q) := by
  have hu := s.shiftJets hA t ht q hq
  have hg := (hA q hq).1.2
  have ha := (hA q hq).2
  rw [op, ha 0 (by decide), ha 1 (by decide), ha 2 (by decide), ha 3 (by decide)] at hg
  have hf := s.source t ht q hq
  rw [op, pow_succ] at hf
  rw [op, hu 0 (by decide), hu 1 (by decide), hu 2 (by decide), hu 3 (by decide)]
  apply mul_left_cancel₀ ht.ne'
  linear_combination (norm := (field_simp; ring)) hf - hg

private theorem Stage.descend (s : Stage (d+1) f A B C) (hA : Coefficient A) :
    Stage d (shiftDown f A) B C (fun _ _ => 0) := by
  refine ⟨s.shiftRegular hA, s.shiftSource hA, s.bnd', ?_, ?_⟩
  · intro k hk a b ha hab hb
    exact ⟨1, zero_lt_one, fun _ _ => by simp⟩
  intro k hk a b ha hab hb
  obtain ⟨K, hK, h⟩ := s.rem k hk a b ha hab hb
  refine ⟨K, hK, ?_⟩
  intro t ht ht' q hq
  have hq' : q ∈ Ioo (0:ℝ) 1 := ⟨ha.trans_le hq.1, hq.2.trans_lt hb⟩
  rw [s.shiftJets hA t ht q hq' k hk]
  rw [← mul_le_mul_iff_right₀ ht, ← abs_of_pos ht, ← abs_mul, abs_of_pos ht]
  convert h t ht ht' q hq using 1
  · congr 1
    field_simp
    ring
  ring

private theorem Stage.coefficient (s : Stage (d+1) f A B C) : Coefficient A :=
  limit_hom f A s.reg s.uniform s.forcing

private theorem tc_all (j : ℕ) (hj : j ≤ 2) : Coefficient (tc j) := by
  have s₀ : Stage 3 F (tc 0) (tc 1) (tc 2) :=
    ⟨fun t ht q hq => F_regular t ht q hq.1 hq.2, fun t ht q hq => F_op t ht q hq.1 hq.2,
      fun k hk => tc_bound 1 k (by decide) hk, fun k hk => tc_bound 2 k (by decide) hk,
      local_quad⟩
  have h₀ := s₀.coefficient
  have s₁ := s₀.descend h₀
  have h₁ := s₁.coefficient
  have s₂ := s₁.descend h₁
  have h₂ := s₂.coefficient
  interval_cases j
  · exact h₀
  · exact h₁
  · exact h₂

theorem tc_hom (j : ℕ) (hj : j ≤ 2) (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
    Hom (tc j 0) q :=
  (tc_all j hj q ⟨hq, hq'⟩).1

theorem tc_jet (j : ℕ) (hj : j ≤ 2) (q : ℝ) (hq : 0 < q) (hq' : q < 1)
    (k : ℕ) (hk : k ≤ 3) :
    jet (tc j 0) q k = tc j k q :=
  (tc_all j hj q ⟨hq, hq'⟩).2 k hk

end Sun518.MS

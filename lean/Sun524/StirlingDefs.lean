import Sun524.PeakDefs
import Sun524.WZDefs

/-! # Local asymptotic estimate for the WZ summands -/

open Filter Topology
namespace Sun524

/-- Uniform control of the factor multiplying the exponential near the peak,
with its limiting value along every sequence of indices approaching the peak. -/
def LocalStirling : Prop :=
  ∃ (δ K : ℝ) (amplitude : ℝ → ℕ → ℝ), 0 < δ ∧ 0 < K ∧
    (∀ᶠ x : ℝ in atTop, ∀ k : ℕ, |(k:ℝ)/x - alpha| < δ →
      Real.sqrt x * F x k = Real.exp (x * rate ((k:ℝ)/x)) * amplitude x k ∧
      |amplitude x k| ≤ K) ∧
    ∀ k : ℝ → ℕ, Tendsto (fun x => (k x:ℝ)/x) atTop (𝓝 alpha) →
      Tendsto (fun x => amplitude x (k x)) atTop
        (𝓝 (Real.sqrt 3 / (4 * Real.pi^2 * Real.sqrt Real.pi)))

end Sun524

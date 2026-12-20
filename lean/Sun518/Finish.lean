import Sun518.FinishAux
import Sun518.MomTaylor
import Sun518.GramAux
import Sun518.SelfPairLimit

/-! # Reduction from the four shifted identities -/

open Asymptotics
open scoped Topology

namespace Sun518

/-- Apply the moment Taylor expansion and the normalized pairing relations. -/
theorem finish
    (h0 : (fun t => J t * (e 0 t - t^2) - e 0 0) =O[𝓝[>] (0:ℝ)] (fun t => t^3))
    (h1 : (fun t => J t * (e 1 t + 2*t) - e 1 0) =O[𝓝[>] (0:ℝ)] (fun t => t^3))
    (h2 : (fun t => J t * (e 2 t - 4) - (e 2 0 - 4)) =O[𝓝[>] (0:ℝ)] (fun t => t^3))
    (hS : (fun t => S t / 375 - (J t * (e 0 0 + t * e 1 0 + t^2 * (e 2 0 - 4)) +
      J t^2 * (8/3*t^2 - (e 0 t + t * e 1 t + t^2 * e 2 t) + (1/2)*edge t t)))
      =O[𝓝[>] (0:ℝ)] (fun t => t^6)) : Reduction := by
  obtain ⟨g00, g01, g02, g11⟩ := gram_of_expansion mom_taylor self_pair_limit
  exact finish_of_gram mom_taylor g00 g01 g02 g11 h0 h1 h2 hS

end Sun518

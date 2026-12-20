import Sun524.WZDefs

/-! # Algebraic identities for the WZ pair in Section 2 -/

namespace Sun524

set_option maxHeartbeats 1600000 in
/-- Equation (2.6) is the WZ identity (2.4) divided by `B x * W x k`. -/
theorem rational (x k : ℝ) (hx : 0 < x) (hk : 0 ≤ k)
    (ha : 2*x-1 ≠ 0) (hb : 4*k-2*x-1 ≠ 0) (hc : 4*(k+1)-2*x-1 ≠ 0) :
    r x * v x k * (2*k+x+1) * H (x+1) - (2*k+x)*H x = u x k * D x (k+1) - D x k := by
  unfold r v u H D
  -- Align the factors across the two shifts before clearing denominators.
  rw [show 2*(x+1)-1 = 2*x+1 by ring,
      show x+1-1 = x by ring,
      show 4*(k+1)^2-1 = (2*k+1)*(2*k+3) by ring,
      show 4*(k+1)+6*x+1 = 4*k+6*x+5 by ring,
      show (k+x+1/2)*(k+x-1/2) = (4*(k+x)^2-1)/4 by ring,
      show k+1/2 = (2*k+1)/2 by ring,
      show k+1+1/2 = (2*k+3)/2 by ring,
      show 2*k+3/2-x = (4*(k+1)-2*x-1)/2 by ring,
      show 2*k-x-1/2 = (4*k-2*x-1)/2 by ring,
      show 2*k+1/2+3*x = (4*k+6*x+1)/2 by ring,
      show 2*k+3/2+3*x = (4*k+6*x+3)/2 by ring,
      show 2*k+3*x+1/2 = (4*k+6*x+1)/2 by ring,
      show 2*k+3*x+3/2 = (4*k+6*x+3)/2 by ring,
      show 2*k+3*x+5/2 = (4*k+6*x+5)/2 by ring,
      show x+1/2 = (2*x+1)/2 by ring,
      show x-1/2 = (2*x-1)/2 by ring]
  field_simp
  unfold L
  grind -linarith only

/-- The lower boundary in (2.5), after division by `B x`. -/
theorem lower_rational (x : ℝ) (hx : 0 < x) (ha : 2*x-1 ≠ 0) :
    D x 0 = r x * M (x+1) - M x - P x / (48*(6*x+1)) := by
  have ha' : x*2 - 1 ≠ 0 := by rwa [mul_comm x 2]
  unfold D L r M P
  rw [show 4*0-2*x-1 = -(2*x+1) by ring,
      show 2*(x+1)-1 = 2*x+1 by ring,
      show 6*(x+1)-1 = 6*x+5 by ring,
      show 3*x+1/2 = (6*x+1)/2 by ring,
      show 3*x+5/2 = (6*x+5)/2 by ring]
  simp only [mul_zero, zero_add]
  field_simp
  ring1

end Sun524

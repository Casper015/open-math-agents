import Mathlib

/-! A quantitative certificate of discrepancy from two adjacent prefix/suffix cuts.
Inputs are products of positive valuation bins below, at and above a
selected odd prime. No logarithms, rounding, or search over graph paths. -/

namespace Unitary1052.TwoSidedCut

/-- Let total demand divided by total supply be R. At a selected prime
let the multiplicative valuation mismatch be k (in either direction).
If all four oriented side ratios are at most c/d, then R*k ≤ (c/d)^2.
No division or positivity of c,d is needed in the cross-multiplied form. -/
theorem jump_bound (l x r L y R c d k : ℕ) (hx : 0 < x) (hy : 0 < y)
    (jump : x = k*y ∨ y = k*x)
    (lowBefore : l*d ≤ L*c) (highFrom : x*r*d ≤ y*R*c)
    (lowThrough : l*x*d ≤ L*y*c) (highAfter : r*d ≤ R*c) :
    (l*x*r)*k*d^2 ≤ (L*y*R)*c^2 := by
  rcases jump with h | h
  · have product := Nat.mul_le_mul lowThrough highFrom
    apply Nat.le_of_mul_le_mul_left _ hy
    calc
      y*((l*x*r)*k*d^2) = (l*x*d)*(x*r*d) := by rw [h]; ring
      _ ≤ (L*y*c)*(y*R*c) := product
      _ = y*((L*y*R)*c^2) := by ring
  · have product := Nat.mul_le_mul lowBefore highAfter
    calc
      (l*x*r)*k*d^2 = y*((l*d)*(r*d)) := by rw [h]; ring
      _ ≤ y*((L*c)*(R*c)) := Nat.mul_le_mul_left y product
      _ = (L*y*R)*c^2 := by ring

end Unitary1052.TwoSidedCut

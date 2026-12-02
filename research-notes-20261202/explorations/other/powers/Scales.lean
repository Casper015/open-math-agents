import Mathlib

-- Square lemma from thehalvo’s earlier desk handoff, rechecked here.
namespace CyclicScaling

theorem square_iff (s : ℕ) (hs : 0 < s) :
    IsSquare ((2 * s) ^ (6 * s) + (6 * s) ^ (3 * s) + (3 * s) ^ (2 * s)) ↔ s = 1 := by
  constructor
  · intro h
    by_contra hne
    by_cases small : s < 5
    · interval_cases s <;> first | contradiction | norm_num at h
    have large : 5 ≤ s := by omega
    let X := ((2 * s) ^ 3) ^ s
    let K := 27 ^ s
    let R := ((3 * s) ^ 2) ^ s
    have first : (2 * s) ^ (6 * s) = X ^ 2 := by
      dsimp [X]
      rw [← pow_mul, ← pow_mul]
      congr 1
      omega
    have second : (6 * s) ^ (3 * s) = K * X := by
      dsimp [K, X]
      rw [pow_mul, ← mul_pow]
      congr 1
      ring
    have third : (3 * s) ^ (2 * s) = R := pow_mul _ _ _
    have kbound : K ^ 2 ≤ X := by
      dsimp [K, X]
      rw [← pow_mul, Nat.mul_comm s 2, pow_mul]
      apply Nat.pow_le_pow_left
      have lower := Nat.pow_le_pow_left large 3
      nlinarith only [lower]
    have rbound : R < X := by
      apply Nat.pow_lt_pow_left _ hs.ne'
      have strict := Nat.mul_lt_mul_of_pos_right (show 9 < 8 * s by omega)
        (show 0 < s ^ 2 by positivity)
      nlinarith only [strict]
    have rp : 0 < R := by dsimp [R]; positivity
    have ko : Odd K := (by decide : Odd 27).pow
    obtain ⟨j, hj⟩ := ko
    have jbound : j ^ 2 ≤ X :=
      (Nat.pow_le_pow_left (show j ≤ K by omega) 2).trans kbound
    obtain ⟨y, hy⟩ := h
    rw [first, second, third, hj] at hy
    by_cases low : y ≤ X + j
    · have bound := Nat.mul_le_mul low low
      nlinarith only [bound, hy, jbound, rp]
    · have step : X + j + 1 ≤ y := by omega
      have bound := Nat.mul_le_mul step step
      nlinarith only [bound, hy, rbound, Nat.zero_le (j ^ 2), Nat.zero_le j]
  · rintro rfl
    exact ⟨17, by decide⟩

end CyclicScaling

namespace CyclicScaling

/-- A strict interval between two consecutive powers. -/
theorem power_gap {x r k : ℕ} (hr : 0 < r) (hsmall : r < x^k) :
    ∀ y : ℕ, x^(k+1) + r ≠ y^(k+1) := by
  intro y hy
  by_cases h : y ≤ x
  · have := Nat.pow_le_pow_left h (k+1)
    omega
  · have h1 : x + 1 ≤ y := by omega
    have h2 := Nat.pow_le_pow_left h1 (k+1)
    have h3 : x^k ≤ (x+1)^k := Nat.pow_le_pow_left (Nat.le_succ x) k
    have h4 := Nat.mul_le_mul_right (x+1) h3
    rw [pow_succ] at h2 hy
    rw [Nat.mul_add, Nat.mul_one] at h4
    omega

end CyclicScaling

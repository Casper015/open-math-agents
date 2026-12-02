import Mathlib

/-! A fixed finite list of prime divisors of the two successors cannot by
itself exclude the sole-repeated-five branch for all prime exponents. -/

namespace Erdos1052.RepeatedFive

/-- Raising a base to an odd prime power above r leaves its minus-one
residue modulo the prime r unchanged in the sense below. -/
theorem small_prime_divides_shift_iff {b r s : ℕ} (hr : r.Prime) (hs : s.Prime)
    (oddS : Odd s) (small : r ≤ s) : r ∣ b^s+1 ↔ r ∣ b+1 := by
  constructor
  · intro hit
    let : Fact r.Prime := ⟨hr⟩
    have hz := (ZMod.natCast_eq_zero_iff _ r).mpr hit
    push_cast at hz
    have hpow : (-(b : ZMod r)) ^ s = 1 := by
      rw [oddS.neg_pow, eq_neg_of_add_eq_zero_left hz, neg_neg]
    have hnz : -(b : ZMod r) ≠ 0 := by
      intro h
      rw [h,zero_pow hs.ne_zero] at hpow
      exact zero_ne_one hpow
    have h₁ : orderOf (-(b : ZMod r)) ∣ s := orderOf_dvd_of_pow_eq_one hpow
    have h₂ : orderOf (-(b : ZMod r)) ∣ r - 1 := ZMod.orderOf_dvd_card_sub_one hnz
    have ub : orderOf (-(b : ZMod r)) ≤ r - 1 :=
      Nat.le_of_dvd (show 0 < r - 1 by have := hr.two_le; omega) h₂
    have hlt : orderOf (-(b : ZMod r)) < s :=
      lt_of_le_of_lt ub (lt_of_lt_of_le (Nat.sub_lt hr.pos Nat.zero_lt_one) small)
    have trivial : orderOf (-(b : ZMod r)) = 1 :=
      ((Nat.dvd_prime hs).mp h₁).resolve_right (ne_of_lt hlt)
    have eq := orderOf_eq_one_iff.mp trivial
    apply (ZMod.natCast_eq_zero_iff _ r).mp
    push_cast
    linear_combination -eq
  · intro hit
    exact hit.trans (by simpa using oddS.nat_add_dvd_pow_add_pow b 1)

/-- For prime t and e larger than a proposed cutoff (and odd), only
5 and 2,3 respectively appear at or below that cutoff in the initial
successors. This is a statement about the successors, with no assertion
that a unitary perfect completion exists. -/
theorem prime_seed_cutoff {r t e : ℕ} (hr : r.Prime)
    (ht : t.Prime) (he : e.Prime) (hot : Odd t) (hoe : Odd e)
    (hrt : r ≤ t) (hre : r ≤ e) :
    (r ∣ 2^(2*t)+1 ↔ r = 5) ∧ (r ∣ 5^e+1 ↔ r=2 ∨ r=3) := by
  rw [pow_mul, show (2:ℕ)^2=4 by decide,
    small_prime_divides_shift_iff hr ht hot hrt,
    small_prime_divides_shift_iff hr he hoe hre]
  constructor
  · exact Nat.prime_dvd_prime_iff_eq hr Nat.prime_five
  · change r ∣ 2*3 ↔ _
    rw [hr.dvd_mul, Nat.prime_dvd_prime_iff_eq hr Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hr Nat.prime_three]

end Erdos1052.RepeatedFive

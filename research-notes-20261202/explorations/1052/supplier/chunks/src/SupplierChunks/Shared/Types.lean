import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Basic

namespace OMA.Supplier139Shared

structure Rules (P : Finset ℕ) : Prop where
  prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  closed : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 17 → ∀ p ∈ P, q ∣ p+1 → q ∈ P
  unique : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 17 → ∀ p ∈ P, ∀ r ∈ P, q ∣ p+1 → q ∣ r+1 → p = r
  square : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 17 → ∀ p ∈ P, ¬ q*q ∣ p+1


structure Cut where
  present : List ℕ
  absent : List ℕ
  keep : List ℕ
  witnesses : List (ℕ × ℕ)

end OMA.Supplier139Shared

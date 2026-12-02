import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.ByContra

namespace OMA.Supplier139Shared

theorem cover (primes values : List ℕ) (limit : ℕ) (one : 1 ∈ values)
    (closed : (primes.all fun p => values.all fun j =>
      decide (limit ≤ j*p) || values.contains (j*p)) = true)
    (k : ℕ) (hk : 0 < k) (hlimit : k < limit)
    (allowed : ∀ p, p.Prime → p ∣ k → p ∈ primes) : k ∈ values := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h1 : k = 1
    · simpa [h1] using one
    have pf := Nat.minFac_prime h1
    have dvd := Nat.minFac_dvd k
    obtain ⟨j, hj⟩ := dvd
    have jk : j < k := by
      have := pf.two_le
      have jp : 0 < j := by by_contra! h; simp [show j=0 by omega] at hj; omega
      nlinarith
    have jpos : 0 < j := by by_contra! h; simp [show j=0 by omega] at hj; omega
    have jdv : j ∣ k := ⟨k.minFac,by simpa [mul_comm] using hj⟩
    have jmem := ih j jk jpos (by omega) (fun p pp d => allowed p pp (d.trans jdv))
    have pmem := allowed _ pf (Nat.minFac_dvd k)
    have hit := List.all_eq_true.mp (List.all_eq_true.mp closed _ pmem) _ jmem
    simp only [Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem] at hit
    have kp : j*k.minFac = k := by simpa [mul_comm] using hj.symm
    rw [kp] at hit
    exact hit.resolve_left (by omega)

end OMA.Supplier139Shared

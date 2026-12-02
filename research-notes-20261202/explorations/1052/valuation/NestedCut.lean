import Mathlib

/-! Capacity bounds for the odd valuation ledger of a unitary perfect candidate.
The input is the exact per-prime ledger, after the Fermat seed and all already
known simple suppliers have been charged. This file is independent of the
bounded-order majority lemma. -/

namespace Unitary1052.NestedCut

open Finset

/-- Number of prime factors of x, counted with multiplicity, in a selected set. -/
def copies (S : Finset ℕ) (x : ℕ) : ℕ := ∑ p ∈ S, x.factorization p

/-- A single positive supplier can pay at most floor(log_L x) selected
copies when each selected prime is at least L. -/
theorem copies_le_log (S : Finset ℕ) {L x : ℕ} (hL : 1 < L) (hx : 0 < x)
    (large : ∀ p ∈ S, L ≤ p) : copies S x ≤ Nat.log L x := by
  classical
  let T := S.filter (fun p => p ∈ x.primeFactors)
  have eq : copies S x = ∑ p ∈ T, x.factorization p := by
    unfold copies T
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hm : p ∈ x.primeFactors
    · simp [hm]
    · have zero : x.factorization p = 0 := by
        by_contra h
        exact hm (show p ∈ x.factorization.support from Finsupp.mem_support_iff.mpr h)
      simp [hm,zero]
  have sub : T ⊆ x.primeFactors := fun p hp => (mem_filter.mp hp).2
  have divides : (∏ p ∈ T, p ^ x.factorization p) ∣ x := by
    calc
      (∏ p ∈ T, p ^ x.factorization p) ∣ ∏ p ∈ x.primeFactors, p ^ x.factorization p :=
        Finset.prod_dvd_prod_of_subset _ _ _ sub
      _ = x := (Nat.prod_primeFactors_pow_factorization hx.ne').symm
  apply (Nat.le_log_iff_pow_le hL hx.ne').mpr
  rw [eq, ← Finset.prod_pow_eq_pow_sum]
  exact (Finset.prod_le_prod' (fun p hp => Nat.pow_le_pow_left
    (large p (mem_filter.mp hp).1) _)).trans (Nat.le_of_dvd hx divides)

/-- For a target set S, charge seed and simple-supplier valuations exactly.
Each remaining row gets only its own integer number of slots. Therefore
subunit remainders of different rows cannot be pooled. -/
theorem residual_cut {ι κ : Type*} (S : Finset ℕ) (simples : Finset ι) (others : Finset κ)
    (e : ℕ → ℕ) (F L : ℕ) (s : ι → ℕ) (u : κ → ℕ)
    (hL : 1 < L) (large : ∀ p ∈ S, L ≤ p) (pos : ∀ j ∈ others, 0 < u j)
    (balance : ∀ p ∈ S, e p = F.factorization p +
        (∑ i ∈ simples, (s i).factorization p) + ∑ j ∈ others, (u j).factorization p) :
    (∑ p ∈ S, e p) ≤ copies S F + (∑ i ∈ simples, copies S (s i)) +
      ∑ j ∈ others, Nat.log L (u j) := by
  classical
  calc
    _ = ∑ p ∈ S, (F.factorization p +
        (∑ i ∈ simples, (s i).factorization p) + ∑ j ∈ others, (u j).factorization p) :=
      Finset.sum_congr rfl balance
    _ = copies S F + (∑ i ∈ simples, copies S (s i)) + ∑ j ∈ others, copies S (u j) := by
      simp only [copies, Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := S) (t := simples), Finset.sum_comm (s := S) (t := others)]
    _ ≤ _ := Nat.add_le_add_left (Finset.sum_le_sum fun j hj => copies_le_log S hL (pos j hj) large) _

/-- If a new seed prime q occurs in the outgoing odd part from a retained
seed vertex p of the same order progression, the divided successor has
a large residual cofactor. r is the entire remaining cofactor, including
any further seed primes. The conclusion is a lower bound on the new
source component p^e. -/
theorem cofactor_penalty {L p q s r e : ℕ} (hp : p ≡ 1 [MOD L]) (hq : q ≡ 1 [MOD L])
    (hs : 2 ≤ s) (hL : 2*s < L) (hqsize : L+1 ≤ q)
    (succEq : p^e+1 = 2*s*q*r) :
    L*(L+1) ≤ p^e+1 := by
  have p1 : p^e ≡ 1 [MOD L] := by simpa using hp.pow e
  have sm : 2*s*r ≡ 2 [MOD L] := calc
    2*s*r ≡ 2*s*q*r [MOD L] := by
      simpa only [mul_one] using ((hq.symm.mul_left (2*s)).mul_right r)
    _ ≡ p^e+1 [MOD L] := by rw [succEq]
    _ ≡ 1+1 [MOD L] := p1.add_right 1
  have rp : 0 < r := by
    by_contra! h
    have hz : r=0 := by omega
    simp [hz] at succEq
  have gt : 2 < 2*s*r := by nlinarith [Nat.mul_le_mul_left (2*s) (show 1 ≤ r by omega)]
  have big := Nat.ModEq.add_le_of_lt sm.symm gt
  rw [succEq]
  calc
    L*(L+1) ≤ (2*s*r)*q := Nat.mul_le_mul (by omega) hqsize
    _ = 2*s*q*r := by ring

end Unitary1052.NestedCut

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
/-! An additive weight on odd factors in the unitary Euler product.
Weights at 2 are omitted. -/
namespace UnitaryPotential
open Finset

def H (m : ℕ) : ℚ :=
  m.factorization.sum (fun p e => if p = 2 then 0 else (e : ℚ) / p)

theorem H_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) : H (x*y) = H x + H y := by
  classical
  unfold H
  rw [Nat.factorization_mul hx hy]
  apply Finsupp.sum_add_index'
  · intro p
    simp
  · intro p a b
    split_ifs <;> push_cast <;> ring

theorem H_prod {ι : Type*} (A : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ A, 0 < f i) :
    H (∏ i ∈ A, f i) = ∑ i ∈ A, H (f i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [H]
  | @insert i A hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, H_mul (hf i (by simp)).ne',
      ih (fun j hj => hf j (mem_insert_of_mem hj))]
    exact (Finset.prod_pos (fun j hj => hf j (mem_insert_of_mem hj))).ne'

theorem H_prime_power {p e : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    H (p^e) = (e : ℚ) / p := by
  simp [H, hp.factorization_pow, h2]

theorem inv_le_H {m : ℕ} (hm : 1 < m) (hodd : Odd m) : 1 / (m : ℚ) ≤ H m := by
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdiv : p ∣ m := Nat.minFac_dvd m
  have hle : p ≤ m := Nat.le_of_dvd (by omega) hdiv
  have h2 : p ≠ 2 := by
    intro he
    have hdiv2 : 2 ∣ m := he ▸ hdiv
    obtain ⟨k,hk⟩ := hodd
    omega
  have hmem : p ∈ m.primeFactors := hp.mem_primeFactors hdiv (by omega)
  have hpow : 0 < m.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
  have hcoeff : (1 : ℚ) ≤ (m.factorization p : ℚ) := by exact_mod_cast (show 1 ≤ m.factorization p by omega)
  unfold H Finsupp.sum
  calc
    1 / (m : ℚ) ≤ 1 / (p : ℚ) := by
      apply one_div_le_one_div_of_le (by exact_mod_cast hp.pos)
      exact_mod_cast hle
    _ ≤ (m.factorization p : ℚ) / p := by gcongr
    _ ≤ _ := by
      have hb := Finset.single_le_sum (f := fun q : ℕ => if q = 2 then 0 else (m.factorization q : ℚ) / q)
        (s := m.factorization.support) (fun q _ => by split_ifs <;> positivity) hmem
      simpa [h2] using hb

/-- Let q(p) be the odd part of p^e(p)+1. Exact odd balance implies the
inequality, independent of any bound on the number or size of the primes. -/
theorem potential_budget (P : Finset ℕ) (e q : ℕ → ℕ) (seed : ℕ)
    (hs : 0 < seed) (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hq : ∀ p ∈ P, Odd (q p))
    (balance : seed * (∏ p ∈ P, q p) = ∏ p ∈ P, p^(e p)) :
    H seed + (∑ p ∈ P, if 1 < q p then (1 : ℚ) / q p else 0) ≤
      ∑ p ∈ P, (e p : ℚ) / p := by
  classical
  have pos p (h : p ∈ P) : 0 < q p := by obtain ⟨k,hk⟩ := hq p h; omega
  have eq := congrArg H balance
  rw [H_mul hs.ne' (Finset.prod_pos pos).ne', H_prod P q pos, H_prod] at eq
  · simp only [Finset.sum_congr rfl (fun p h => H_prime_power (e := e p) (hp p h).1 (hp p h).2)] at eq
    rw [← eq]
    apply add_le_add_right
    apply Finset.sum_le_sum
    intro p h
    split_ifs with he
    · exact inv_le_H he (hq p h)
    · have : q p = 1 := by have := pos p h; omega
      simp [this,H]
  · exact fun p h => pow_pos (hp p h).1.pos _
end UnitaryPotential
#print axioms UnitaryPotential.potential_budget

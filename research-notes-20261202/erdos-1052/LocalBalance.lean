import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! A finite congruence sieve for the unitary-divisor equation can admit
arbitrarily large candidate dyadic exponents. The congruence here compares
the odd quotients after cancelling the common power of two. -/
namespace UnitaryLocalBalance
open Finset

private lemma product_one {S : Finset ℕ} {M : ℕ} (f : ℕ → ℕ)
    (h : ∀ x ∈ S, f x ≡ 1 [MOD M]) : (∏ x ∈ S, f x) ≡ 1 [MOD M] := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; rfl
  | @insert x S hx ih =>
    rw [Finset.prod_insert hx]
    simpa using (h x (by simp)).mul (ih fun y hy => h y (mem_insert_of_mem hy))

/-- The ordinary primes contribute one power of two apiece, and the
distinguished prime contributes two. The two odd quotients agree modulo
both the prescribed odd modulus and the prescribed power of two. -/
theorem normalized_balance (s M a q : ℕ) (S : Finset ℕ)
    (hm : Nat.Coprime 2 M) (hs : s ≤ a) (ha : 2 ^ a ≡ 1 [MOD M])
    (hq : q ≡ 1 [MOD M]) (hz : (q + 1) / 4 ≡ q [MOD 2 ^ s])
    (hq4 : 4 ∣ q + 1)
    (hS : ∀ p ∈ S, p ≡ 1 [MOD 2 * (2 ^ s * M)]) :
    ((2 ^ a + 1) * ((q + 1) / 4) * ∏ p ∈ S, (p + 1) / 2) ≡
      (q * ∏ p ∈ S, p) [MOD 2 ^ s * M] := by
  let D := 2 ^ s * M
  have ho p (hp : p ∈ S) : p % 2 = 1 :=
    (hS p hp).of_dvd (dvd_mul_right 2 D)
  have half p (hp : p ∈ S) : (p + 1) / 2 ≡ 1 [MOD D] := by
    apply Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0)
    have e : 2 * ((p + 1) / 2) = p + 1 := by have := ho p hp; omega
    simpa only [e, Nat.mul_one] using (hS p hp).add_right 1
  have halves := product_one (fun p => (p + 1) / 2) half
  have whole := product_one id (fun p hp => (hS p hp).of_dvd (dvd_mul_left D 2))
  have hz' : 2 * ((q + 1) / 4) ≡ 1 [MOD M] := by
    apply Nat.ModEq.cancel_left_of_coprime hm.symm
    have e : 2 * (2 * ((q+1)/4)) = q+1 := by omega
    simpa only [e, Nat.mul_one] using hq.add_right 1
  have twoSide : (2 ^ a + 1) ≡ 1 [MOD 2 ^ s] := by
    have h : 2 ^ a ≡ 0 [MOD 2 ^ s] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 hs)
    simpa using h.add_right 1
  apply (Nat.modEq_and_modEq_iff_modEq_mul (hm.pow_left s)).mp
  constructor
  · have hh := halves.of_dvd (dvd_mul_right (2^s) M)
    have hw := whole.of_dvd (dvd_mul_right (2^s) M)
    have left := (twoSide.mul hz).mul hh
    simp only [one_mul] at left
    simpa [id] using left.trans ((Nat.ModEq.refl q).mul hw.symm)
  · have hh := halves.of_dvd (dvd_mul_left M (2^s))
    have hw := whole.of_dvd (dvd_mul_left M (2^s))
    have hleft : (2^a+1)*((q+1)/4) ≡ 1 [MOD M] :=
      ((ha.add_right 1).mul_right _).trans hz'
    simpa [id] using (hleft.mul hh).trans (hq.symm.mul hw.symm)

end UnitaryLocalBalance

namespace UnitaryLocalBalance
open Finset

private theorem specialPrime (s M B : ℕ) (hm : (2 : ℕ).Coprime M) :
    ∃ q > B, q.Prime ∧ q ≡ 1 [MOD M] ∧ 4 ∣ q+1 ∧
      (q+1)/4 ≡ q [MOD 2^s] := by
  let d := 2^(s+2)
  have hpos : 0 < d := by positivity
  have h3 : (3 : ℕ).Coprime d := (by decide : Nat.Coprime 3 2).pow_right _
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.totient_pos.mpr hpos).ne'
  have hinv : 3*(3^t) ≡ 1 [MOD d] := by simpa [ht,pow_succ'] using (Nat.ModEq.pow_totient h3)
  let r := Nat.chineseRemainder (hm.pow_left (s+2)) (3^t) 1
  have hr : (r.val).Coprime (d*M) := by
    apply Nat.Coprime.mul_right
    · change Nat.gcd r.val d = 1
      rw [r.property.1.gcd_eq]
      exact h3.pow_left t
    · change Nat.gcd r.val M = 1
      rw [r.property.2.gcd_eq, Nat.gcd_one_left]
  have hM : M ≠ 0 := by
    intro e
    subst M
    exact (by decide : ¬ Nat.Coprime 2 0) hm
  obtain ⟨q,hqB,hprime,hq⟩ := Nat.forall_exists_prime_gt_and_modEq B
    (mul_ne_zero hpos.ne' hM) hr
  have hqM := (hq.of_dvd (dvd_mul_left M d)).trans r.property.2
  have hqd := (hq.of_dvd (dvd_mul_right d M)).trans r.property.1
  have h3q := (hqd.mul_left 3).trans hinv
  have hd : d = 4 * 2^s := by dsimp [d]; ring
  have h4 : 3*q % 4 = 1 := h3q.of_dvd (hd ▸ dvd_mul_right 4 (2^s))
  have hdiv : 4 ∣ q+1 := by omega
  refine ⟨q,hqB,hprime,hqM,hdiv, Nat.ModEq.mul_left_cancel' (by decide : 4 ≠ 0) ?_⟩
  rw [show 4*((q+1)/4) = q+1 by omega, ← hd]
  simpa only [show q + 3*q = 4*q by ring] using (h3q.add_left q).symm

private theorem ordinaryPrimes (D B k : ℕ) (hD : 0 < D) :
    ∃ S : Finset ℕ, S.card = k ∧ ∀ p ∈ S, B < p ∧ p.Prime ∧ p ≡ 1 [MOD D] := by
  induction k with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨S,hcard,hS⟩ := ih
    obtain ⟨p,hbig,hp,hres⟩ := Nat.forall_exists_prime_gt_and_modEq
      (max B (S.sup id)) hD.ne' (Nat.coprime_one_left D)
    have fresh : p ∉ S := fun h => by
      have hle : p ≤ S.sup id := Finset.le_sup (f := id) h
      omega
    refine ⟨insert p S, by simp [fresh,hcard], ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hold
    · exact ⟨by omega,hp,hres⟩
    · exact hS x hold

/-- For every odd test modulus, every two-adic precision and every cutoff,
the normalized local tests are compatible with large prime factors and a
large dyadic exponent. The odd part of the candidate is squarefree. -/
theorem unbounded_local_models (s M B : ℕ) (hm : (2 : ℕ).Coprime M) :
    ∃ a q : ℕ, ∃ S : Finset ℕ, B < a ∧ s ≤ a ∧ S.card + 1 = a ∧
      B < q ∧ q.Prime ∧ q ∉ S ∧ 4 ∣ q+1 ∧
      (∀ p ∈ S, B < p ∧ p.Prime ∧ p ≡ 1 [MOD 2 * (2 ^ s * M)]) ∧
      (¬ q ∣ (2^a+1) * (q+1) * ∏ p ∈ S, (p+1)) ∧
      ((2^a+1) * ((q+1)/4) * ∏ p ∈ S, (p+1)/2) ≡ (q * ∏ p ∈ S, p) [MOD 2^s*M] := by
  have hM : 0 < M := by
    apply Nat.pos_of_ne_zero
    intro e
    subst M
    exact (by decide : ¬ Nat.Coprime 2 0) hm
  obtain ⟨q,hqB,hprime,hq,h4,hz⟩ := specialPrime s M (max B 2) hm
  have qgt : 2 < q := by omega
  let k := (q-1) * (1 + B + s)
  let a := M.totient*k
  have hk : k ≤ a := Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr hM)
  have hlow : 1+B+s ≤ k := Nat.le_mul_of_pos_left _ (by omega)
  have hB : B < a := by omega
  have hs : s ≤ a := by omega
  have ha : 2^a ≡ 1 [MOD M] := by
    simpa [a,pow_mul] using ((Nat.ModEq.pow_totient hm).pow k)
  obtain ⟨S,hcard,hS⟩ := ordinaryPrimes (2 * (2^s*M) * q) (max B q) (a-1) (by positivity)
  refine ⟨a,q,S,hB,hs,by omega,by omega,hprime,fun h => ?_,h4,?_,?_,?_⟩
  · have := (hS q h).1; omega
  · intro p hp
    exact ⟨lt_of_le_of_lt (le_max_left _ _) (hS p hp).1,(hS p hp).2.1, (hS p hp).2.2.of_mul_right q⟩
  · have hcop : (2 : ℕ).Coprime q := Nat.prime_two.coprime_iff_not_dvd.mpr
        (fun h => by rcases (Nat.dvd_prime hprime).mp h with bad | bad <;> omega)
    have haQ : 2^a ≡ 1 [MOD q] := by
      have power := (Nat.ModEq.pow_totient hcop).pow (M.totient * (1+B+s))
      rw [Nat.totient_prime hprime, ← pow_mul, one_pow] at power
      convert power using 2 <;> dsimp [a,k] <;> ring
    have nope {y : ℕ} (h : y ≡ 2 [MOD q]) : ¬ q ∣ y := by
      intro hdiv
      have r := (Nat.modEq_zero_iff_dvd.mpr hdiv).symm.trans h
      have : q ∣ 2 := Nat.modEq_zero_iff_dvd.mp r.symm
      exact (not_le_of_gt qgt) (Nat.le_of_dvd (by decide) this)
    have notseed := nope (haQ.add_right 1)
    have notself : ¬ q ∣ q+1 := by
      intro h
      have h1 : q ∣ 1 := (Nat.dvd_add_right (dvd_refl q)).mp h
      have hle := Nat.le_of_dvd (by decide : 0 < 1) h1
      omega
    have notprod : ¬q ∣ ∏ p ∈ S, (p+1) := hprime.prime.not_dvd_finsetProd
      (fun p hp => nope (((hS p hp).2.2.of_mul_left _).add_right 1))
    simpa only [hprime.dvd_mul, not_or] using And.intro (And.intro notseed notself) notprod
  · exact normalized_balance s M a q S hm hs ha hq hz h4 (fun p hp => (hS p hp).2.2.of_mul_right q)

end UnitaryLocalBalance
#print axioms UnitaryLocalBalance.unbounded_local_models

import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib.NumberTheory.LucasPrimality

/-! Three small certificates for an odd exponent on the sole repeated odd base 5.
The fixed-depth modular computation reduces after each four-bit block.
The modular powering proof and prime-factor extraction follow the registry
reductions R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R3.H1.R1.H2.R1 and R2.H2.R7.H2.R1. -/

namespace Erdos1052.RepeatedFiveSmall
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private def modPower (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f + 1, a, e => (modPower m f a (e / 16)) ^ 16 * a ^ (e % 16) % m

private theorem modPower_eq (m : ℕ) : ∀ f a e : ℕ, e < 16 ^ f → modPower m f a e = a ^ e % m
  | 0, a, e, h => by
    have he : e = 0 := by simpa using h
    rw [he, pow_zero]
    rfl
  | f + 1, a, e, h => by
    have hlt : e / 16 < 16 ^ f := by
      rw [pow_succ] at h
      omega
    unfold modPower
    rw [modPower_eq m f a (e / 16) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 16, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

private theorem shift_of_residue (m d f : ℕ) (hm : 1 < m) (hd : d < 16^f)
    (h : modPower m f 5 d + 1 = m) : m ∣ 5^d + 1 := by
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, ← modPower_eq m f 5 d hd, Nat.mod_eq_of_lt hm, h, Nat.mod_self]

private theorem residue907 : 27970067 ∣ (5:ℕ)^(907^2) + 1 :=
  shift_of_residue _ _ 5 (by decide) (by decide) (by decide +kernel)

private theorem residue937 : 566846637347 ∣ (5:ℕ)^(937^2) + 1 :=
  shift_of_residue _ _ 5 (by decide) (by decide) (by decide +kernel)

private theorem residue2269 : 122527 ∣ (5:ℕ)^2269 + 1 :=
  shift_of_residue _ _ 3 (by decide) (by decide) (by decide +kernel)

private theorem exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨m, hm⟩ := hqd
      have hm2 : m % 3 = 2 := by
        have : (N.minFac * m) % 3 = 2 := by rw [← hm]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hmlt : m < N := by
        have := hq.two_le
        have hm0 : 0 < m := by omega
        calc m < N.minFac * m := by nlinarith
          _ = N := hm.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih m hmlt hm2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hm.symm), hp2⟩

private theorem odd_shift_dvd (x : ℕ) {k : ℕ} (hk : Odd k) :
    x + 1 ∣ x ^ k + 1 := by
  simpa using hk.nat_add_dvd_pow_add_pow x 1

private theorem component_shift {n x : ℕ} (hn : IsUnitaryPerfect n)
    (hx : x ∈ n.primeFactors) : x ^ n.factorization x + 1 ∣ 2 * n := by
  rw [← prod_eq_two_mul hn, add_comm]
  exact Finset.dvd_prod_of_mem _ hx

/-- Two components congruent to minus one modulo three, both raised
to odd exponents, consume two distinct factors of three. Includes base two. -/
private theorem unique_donor {n p r : ℕ} (hn : IsUnitaryPerfect n) (h9 : ¬ 9 ∣ n)
    (hp : p ∈ n.primeFactors) (hr : r ∈ n.primeFactors)
    (hp3 : p % 3 = 2) (hr3 : r % 3 = 2)
    (he : Odd (n.factorization p)) (hf : Odd (n.factorization r)) : p = r := by
  by_contra hne
  let f := fun q => 1 + q ^ n.factorization q
  have three (q : ℕ) (hq : q % 3 = 2) (ho : Odd (n.factorization q)) : 3 ∣ f q :=
    (show 3 ∣ q + 1 by omega).trans (by simpa [f, add_comm] using odd_shift_dvd q ho)
  have hsub : ({p, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> assumption
  have hd := Finset.prod_dvd_prod_of_subset _ _ f hsub
  have hpr : f p * f r ∣ 2 * n := by
    simpa [Finset.prod_insert, hne, f, prod_eq_two_mul hn] using hd
  have h := (Nat.mul_dvd_mul (three p hp3 he) (three r hr3 hf)).trans hpr
  omega


private theorem in_support {n r : ℕ} (hn : IsUnitaryPerfect n) (hr : r.Prime)
    (hr2 : r ≠ 2) (h : r ∣ 2*n) : r ∈ n.primeFactors := by
  exact Nat.mem_primeFactors.mpr ⟨hr, (hr.dvd_mul.mp h).resolve_left
    (fun H => hr2 (((Nat.dvd_prime Nat.prime_two).mp H).resolve_left hr.ne_one)), hn.2.ne'⟩

/-- All odd primes other than 5 occur to exponent at most one. -/
private theorem simple {n r : ℕ} (hn : IsUnitaryPerfect n)
    (onlyFive : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (hr : r ∈ n.primeFactors) (r2 : r ≠ 2) (r5 : r ≠ 5) : n.factorization r = 1 := by
  have pr := Nat.prime_of_mem_primeFactors hr
  have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
  by_contra h
  have hd := (pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (show 2 ≤ n.factorization r by omega)
  exact r5 ((onlyFive r).mp ⟨pr, r2, hd⟩)

private theorem five_mem {n : ℕ} (hn : IsUnitaryPerfect n)
    (onlyFive : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) : 5 ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨Nat.prime_five, (show 5 ∣ 5^2 by decide).trans
    ((onlyFive 5).mpr rfl).2.2, hn.2.ne'⟩

private theorem from_seed {n d w : ℕ} (hn : IsUnitaryPerfect n)
    (onlyFive : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (ho : Odd (n.factorization 5)) (hd : d ∣ n.factorization 5)
    (hw : w ∣ 5^d + 1) : w ∣ 2*n := by
  obtain ⟨j,hj⟩ := hd
  have oj := (Nat.odd_mul.mp (hj ▸ ho : Odd (d*j))).2
  have lift : 5^d+1 ∣ 5^n.factorization 5+1 := by
    rw [hj,pow_mul]; exact odd_shift_dvd _ oj
  exact hw.trans (lift.trans (component_shift hn (five_mem hn onlyFive)))

private theorem forbidden {n w : ℕ} (hn : IsUnitaryPerfect n)
    (onlyFive : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (ho : Odd (n.factorization 5)) (hw : w ∣ 2*n)
    (h2 : ¬ 2 ∣ w) (h5 : ¬ 5 ∣ w) (h3 : w%3=2) : False := by
  obtain ⟨r,pr,rd,r3⟩ := exists_prime_mod3 w h3
  have r2 : r ≠ 2 := fun eq => h2 (eq ▸ rd)
  have r5 : r ≠ 5 := fun eq => h5 (eq ▸ rd)
  have hr := in_support hn pr r2 (rd.trans hw)
  have h9 : ¬ 9 ∣ n := fun H => by
    have bad := (onlyFive 3).mp ⟨Nat.prime_three, by decide, H⟩
    omega
  have hrOdd : Odd (n.factorization r) := by rw [simple hn onlyFive hr r2 r5]; decide
  exact r5 (unique_donor hn h9 hr (five_mem hn onlyFive) r3 (by decide) hrOdd ho)

theorem not_dvd_907_sq {n : ℕ} (hn : IsUnitaryPerfect n)
    (onlyFive : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (ho : Odd (n.factorization 5)) : ¬ 907^2 ∣ n.factorization 5 := by
  intro hd
  exact forbidden hn onlyFive ho (from_seed hn onlyFive ho hd residue907)
    (by decide) (by decide) (by decide)

theorem not_dvd_937_sq {n : ℕ} (hn : IsUnitaryPerfect n)
    (onlyFive : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (ho : Odd (n.factorization 5)) : ¬ 937^2 ∣ n.factorization 5 := by
  intro hd
  exact forbidden hn onlyFive ho (from_seed hn onlyFive ho hd residue937)
    (by decide) (by decide) (by decide)

private theorem next_factor {n r q : ℕ} (hn : IsUnitaryPerfect n)
    (onlyFive : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (hr : r ∣ 2*n) (pr : r.Prime) (r2 : r ≠ 2) (r5 : r ≠ 5)
    (hqr : q ∣ r+1) : q ∣ 2*n := by
  have hmem := in_support hn pr r2 hr
  have h := component_shift hn hmem
  rw [simple hn onlyFive hmem r2 r5, pow_one] at h
  exact hqr.trans h

-- Base 3 has order 122526 modulo 122527. The prime divisors of
-- 122526 = 2 * 3^3 * 2269 give the three proper-power checks.
private theorem prime122527 : Nat.Prime 122527 := by
  have residue (d : ℕ) (hd : d < 16^5) :
      (3 : ZMod 122527)^d = (modPower 122527 5 3 d : ZMod 122527) := by
    rw [modPower_eq 122527 5 3 d hd, ZMod.natCast_mod, Nat.cast_pow]
  have h2269 : Nat.Prime 2269 := by norm_num1
  apply lucas_primality 122527 (3 : ZMod 122527)
  · change (3 : ZMod 122527)^122526 = 1
    rw [residue 122526 (by decide)] <;> decide +kernel
  · intro q hq hd
    rw [show (122527 : ℕ) - 1 = 2 * 3 * 3 * 3 * 2269 by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq h2269] at hd
    have hq_cases : q = 2 ∨ q = 3 ∨ q = 2269 := by tauto
    rcases hq_cases with rfl | rfl | rfl
    · change (3 : ZMod 122527)^61263 ≠ 1
      rw [residue 61263 (by decide)] <;> decide +kernel
    · change (3 : ZMod 122527)^40842 ≠ 1
      rw [residue 40842 (by decide)] <;> decide +kernel
    · change (3 : ZMod 122527)^54 ≠ 1
      rw [residue 54 (by decide)] <;> decide +kernel

private theorem prime547 : Nat.Prime 547 := by decide +kernel

theorem not_dvd_2269 {n : ℕ} (hn : IsUnitaryPerfect n)
    (onlyFive : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (ho : Odd (n.factorization 5)) : ¬ 2269 ∣ n.factorization 5 := by
  intro hd
  have hroot := from_seed hn onlyFive ho hd residue2269
  have h547 : 547 ∣ 2*n := next_factor hn onlyFive hroot prime122527 (by decide) (by decide) (by decide)
  have h137 : 137 ∣ 2*n := next_factor hn onlyFive h547 prime547 (by decide) (by decide) (by decide)
  exact forbidden hn onlyFive ho h137 (by decide) (by decide) (by decide)

end Erdos1052.RepeatedFiveSmall

import SupplierChunks.Triple
import SupplierChunks.Shared.Balance
import SupplierChunks.FinalNumbers


open OMA.Supplier139Shared (balance_q)
namespace OMA.ThirdSupplier139
open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

theorem val_lower {n k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (T : Finset ℕ) (sub : T ⊆ n.primeFactors)
    (one : ∀ p ∈ T, n.factorization p = 1)
    (cert : 2 * 2^k ∣ ∏ p ∈ T, (p+1)) : k ≤ padicValNat 2 n := by
  have eq : (∏ p ∈ T, (p+1)) = ∏ p ∈ T, (1+p^n.factorization p) := by
    refine Finset.prod_congr rfl fun p h => ?_
    rw [one p h,pow_one,add_comm]
  have hd := Finset.prod_dvd_prod_of_subset T n.primeFactors (fun p => 1+p^n.factorization p) sub
  rw [prod_eq_two_mul hn] at hd
  rw [eq] at cert
  have hp := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (cert.trans hd)
  rw [← Nat.factorization_def n Nat.prime_two]
  exact (Nat.prime_two.pow_dvd_iff_le_factorization hn.2.ne').mp hp

/-- Necessary conditions for the surviving H2 under its actual assumptions.
The congruence on the binary exponent is sufficient; no lower bound on it is assumed. -/
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem obstruction (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (hn5 : 5 ∣ n) (he4 : 4 ∣ n.factorization 17) (hn139 : 139 ∣ n)
    (ha4 : padicValNat 2 n % 8 = 4)
    (five : ∀ p ∈ ({31,61,67,127,271} : Finset ℕ), p ∣ n) :
    28 ≤ padicValNat 2 n ∧
      ((277 ∣ n ∧ ¬ (487 ∣ n ∧ 541 ∣ n ∧ 577 ∣ n)) ∨
       (¬ 277 ∣ n ∧ 487 ∣ n ∧ 541 ∣ n ∧ 577 ∣ n ∧ 36 ≤ padicValNat 2 n)) := by
  obtain ⟨d17,simples⟩ := simple_of_unique_repeated hn.2.ne' repeated
  have mem17 := Nat.mem_primeFactors.mpr ⟨show Nat.Prime 17 by decide,d17,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn mem17 (by decide) simples
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({17} : Finset ℕ))
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  change (2 ^ padicValNat 2 n+1)*(1+17^n.factorization 17)*(∏ p ∈ P,(p+1)) =
    2^(padicValNat 2 n+1)*17^n.factorization 17*(∏ p ∈ P,p) at E
  obtain ⟨clos, _⟩ := facts hP (prime_dvd_prime_pow (z:=17) (e:=n.factorization 17) (by decide)) E
  have put (p : ℕ) (pr : p.Prime) (dv : p ∣ n) (h2 : p ≠ 2) (hz : p ≠ 17) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨pr,dv,hn.2.ne'⟩⟩,
      by simpa using hz⟩
  have f5 := put 5 (by decide) hn5 (by decide) (by decide)
  have f139 := put 139 (by decide) hn139 (by decide) (by decide)
  have f3 := clos 3 (by decide) (by decide) (by decide) 5 f5 (by decide)
  have f7 := clos 7 (by decide) (by decide) (by decide) 139 f139 (by decide)
  have f31 := put 31 (by decide) (five 31 (by decide)) (by decide) (by decide)
  have f61 := put 61 (by decide) (five 61 (by decide)) (by decide) (by decide)
  have f67 := put 67 (by decide) (five 67 (by decide)) (by decide) (by decide)
  have f127 := put 127 (by decide) (five 127 (by decide)) (by decide) (by decide)
  have f271 := put 271 (by decide) (five 271 (by decide)) (by decide) (by decide)
  let S : Finset ℕ := {3,5,7,31,61,67,127,139,271}
  have SS : S ⊆ P := by
    intro p h; simp only [S,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have mem {q : ℕ} (hq : q ∈ P) : q ∈ n.primeFactors :=
    Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1
  have simple {q : ℕ} (hq : q ∈ P) : n.factorization q = 1 :=
    simples q (mem hq) (hP q hq).2 (by simpa using (Finset.mem_filter.mp hq).2)
  have bound := val_lower (k:=26) hn S (fun _ h => mem (SS h))
    (fun _ h => simple (SS h)) OMA.Supplier139FinalNumbers.basePower
  have lower : 28 ≤ padicValNat 2 n := by omega
  refine ⟨lower,?_⟩
  by_cases d277 : 277 ∣ n
  · left
    refine ⟨d277,?_⟩
    rintro ⟨d487,d541,d577⟩
    let V : Finset ℕ := insert 277 (insert 487 (insert 541 (insert 577 S)))
    have vP : V ⊆ P := by
      intro p h; simp only [V,Finset.mem_insert] at h
      rcases h with rfl | rfl | rfl | rfl | h
      · exact put _ (by decide) d277 (by decide) (by decide)
      · exact put _ (by decide) d487 (by decide) (by decide)
      · exact put _ (by decide) d541 (by decide) (by decide)
      · exact put _ (by decide) d577 (by decide) (by decide)
      · exact SS h
    let W := fun p : ℕ => 1+1/(p:ℚ)
    have above : 2 < ∏ p ∈ V,W p := OMA.Supplier139FinalNumbers.aboveTwo
    have le : (∏ p ∈ V,W p) ≤ ∏ p ∈ P,W p :=
      Finset.prod_le_prod_of_subset_of_one_le vP (fun p _ => by dsimp [W]; positivity)
        (fun p _ _ => le_add_of_nonneg_right (show (0:ℚ) ≤ 1/(p:ℚ) by positivity))
    have bal := balance_q hP E
    have seed : (1:ℚ) ≤ (1+1/(2:ℚ)^padicValNat 2 n)*(1+1/(17:ℚ)^n.factorization 17) :=
      one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
        (le_add_of_nonneg_right (by positivity))
    have cmp := mul_le_mul_of_nonneg_right seed
      (Finset.prod_nonneg (s:=P) (f:=W) (fun p _ => by dsimp [W]; positivity))
    change (1+1/(2:ℚ)^padicValNat 2 n)*(1+1/(17:ℚ)^n.factorization 17)*(∏ p ∈ P,W p) = 2 at bal
    rw [bal,one_mul] at cmp
    exact (not_lt_of_ge (le.trans cmp)) above
  · right
    rcases OMA.case139_triple_split n hn repeated hn5 he4 hn139 (by omega) five with d | h
    · exact (d277 d).elim
    obtain ⟨d487,d541,d577⟩ := h
    have t487 := put 487 (by decide) d487 (by decide) (by decide)
    have t541 := put 541 (by decide) d541 (by decide) (by decide)
    have t577 := put 577 (by decide) d577 (by decide) (by decide)
    let T := insert 487 (insert 541 (insert 577 S))
    have tp : T ⊆ P := by
      intro p h; simp only [T,Finset.mem_insert] at h
      rcases h with rfl | rfl | rfl | h
      · exact t487
      · exact t541
      · exact t577
      · exact SS h
    have lower' := val_lower (k:=31) hn T (fun _ h => mem (tp h))
      (fun _ h => simple (tp h)) OMA.Supplier139FinalNumbers.extraPower
    exact ⟨d277,d487,d541,d577,by omega⟩

end OMA.ThirdSupplier139

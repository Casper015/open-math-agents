import SupplierChunks.Large.Support
import SupplierChunks.Large.Impossible
import SupplierChunks.Large.Case01
import SupplierChunks.Large.Case02
import SupplierChunks.Large.Case03
import SupplierChunks.Large.Case04
import SupplierChunks.Large.Case05
import SupplierChunks.Large.Case06
import SupplierChunks.Large.Case07
import SupplierChunks.Large.Case08
import SupplierChunks.Large.Case09
import SupplierChunks.Large.Case10
import SupplierChunks.Large.Case11
import SupplierChunks.Large.Case12
import SupplierChunks.Large.Case13
import SupplierChunks.Large.Case14
import SupplierChunks.Large.Case15
import SupplierChunks.Large.Case16
import SupplierChunks.Large.Case17


open OMA.Supplier139Shared (Rules)
open OMA.ThirdSupplier139
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem OMA.case139_must_277_or_487 (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (hn5 : 5 ∣ n) (he4 : 4 ∣ n.factorization 17) (hn139 : 139 ∣ n)
    (ha : 20 ≤ padicValNat 2 n)
    (five : ∀ p ∈ ({31,61,67,127,271} : Finset ℕ), p ∣ n) :
    277 ∣ n ∨ 487 ∣ n := by
  obtain ⟨d17, simples⟩ := simple_of_unique_repeated hn.2.ne' repeated
  have pr17 : Nat.Prime 17 := by norm_num
  have mem17 := Nat.mem_primeFactors.mpr ⟨pr17,d17,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn mem17 (by decide) simples
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({17} : Finset ℕ))
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  change (2^padicValNat 2 n+1)*(1+17^n.factorization 17)*(∏ p ∈ P, (p+1)) =
    2^(padicValNat 2 n+1)*17^n.factorization 17*(∏ p ∈ P, p) at E
  have he2 := (pr17.pow_dvd_iff_le_factorization hn.2.ne').mp ((repeated 17).mpr rfl).2.2
  have he : 4 ≤ n.factorization 17 := by omega
  obtain ⟨clos, _, uniq, _, _, nsq, _, _⟩ :=
    facts hP (prime_dvd_prime_pow (z:=17) (e:=n.factorization 17) pr17) E
  have R : Rules P :=
    ⟨hP, (fun q hq h2 hz => clos q hq h2 (by simpa using hz)),
     (fun q hq h2 hz => uniq q hq h2 (by simpa using hz)),
     (fun q hq h2 hz => nsq q hq h2 (by simpa using hz))⟩
  have put (p : ℕ) (pr : p.Prime) (dv : p ∣ n) (h2 : p ≠ 2) (hz : p ≠ 17) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨pr,dv,hn.2.ne'⟩⟩,
      by simpa using hz⟩
  have f5 := put 5 (by decide) hn5 (by decide) (by decide)
  have f139 := put 139 (by decide) hn139 (by decide) (by decide)
  have f3 := R.closed 3 (by decide) (by decide) (by decide) 5 f5 (by decide)
  have f7 := R.closed 7 (by decide) (by decide) (by decide) 139 f139 (by decide)
  have h31 := put 31 (by decide) (five 31 (by decide)) (by decide) (by decide)
  have h61 := put 61 (by decide) (five 61 (by decide)) (by decide) (by decide)
  have h67 := put 67 (by decide) (five 67 (by decide)) (by decide) (by decide)
  have h127 := put 127 (by decide) (five 127 (by decide)) (by decide) (by decide)
  have h271 := put 271 (by decide) (five 271 (by decide)) (by decide) (by decide)
  by_contra! none
  obtain ⟨no277,no487⟩ := none
  have missing (p : ℕ) (bad : ¬ p ∣ n) : p ∉ P :=
    fun mem => bad (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp mem).1))
  have n277 := missing 277 no277
  have n487 := missing 487 no487
  have base := baseList R f5 f139 h61 n277 n487
  have reject := impossible R (padicValNat 2 n) (n.factorization 17) ha he E base
  by_cases opt541 : 541 ∈ P
  · by_cases opt1951 : 1951 ∈ P
    · by_cases opt2143 : 2143 ∈ P
      · by_cases opt4447 : 4447 ∈ P
        · by_cases opt4327 : 4327 ∈ P
          · by_cases opt15607 : 15607 ∈ P
            · by_cases opt4621 : 4621 ∈ P
              · by_cases opt16381 : 16381 ∈ P
                · by_cases opt1153 : 1153 ∈ P
                  · by_cases opt34543 : 34543 ∈ P
                    · by_cases opt9241 : 9241 ∈ P
                      · by_cases opt147583 : 147583 ∈ P
                        · by_cases opt18481 : 18481 ∈ P
                          · by_cases opt8893 : 8893 ∈ P
                            · by_cases opt591391 : 591391 ∈ P
                              · exact reject case1 case1Ok (by intro q h; simp only [case1, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by intro q h; simp only [case1, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> assumption)
                              · exact reject case2 case2Ok (by intro q h; simp only [case2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by intro q h; simp only [case2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> assumption)
                            · exact reject case3 case3Ok (by intro q h; simp only [case3, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by intro q h; simp only [case3, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> assumption)
                          · exact reject case4 case4Ok (by intro q h; simp only [case4, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by intro q h; simp only [case4, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> assumption)
                        · exact reject case5 case5Ok (by intro q h; simp only [case5, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by intro q h; simp only [case5, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> assumption)
                      · exact reject case6 case6Ok (by intro q h; simp only [case6, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by intro q h; simp only [case6, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> assumption)
                    · exact reject case7 case7Ok (by intro q h; simp only [case7, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by intro q h; simp only [case7, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> assumption)
                  · exact reject case8 case8Ok (by intro q h; simp only [case8, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by intro q h; simp only [case8, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> assumption)
                · exact reject case9 case9Ok (by intro q h; simp only [case9, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by intro q h; simp only [case9, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> assumption)
              · exact reject case10 case10Ok (by intro q h; simp only [case10, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by intro q h; simp only [case10, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> assumption)
            · by_cases opt4621 : 4621 ∈ P
              · exact reject case11 case11Ok (by intro q h; simp only [case11, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) (by intro q h; simp only [case11, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> assumption)
              · exact reject case12 case12Ok (by intro q h; simp only [case12, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> assumption) (by intro q h; simp only [case12, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> assumption)
          · exact reject case13 case13Ok (by intro q h; simp only [case13, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> assumption) (by intro q h; simp only [case13, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> assumption)
        · exact reject case14 case14Ok (by intro q h; simp only [case14, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> assumption) (by intro q h; simp only [case14, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> assumption)
      · exact reject case15 case15Ok (by intro q h; simp only [case15, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> assumption) (by intro q h; simp only [case15, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> assumption)
    · exact reject case16 case16Ok (by intro q h; simp only [case16, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl <;> assumption) (by intro q h; simp only [case16, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> assumption)
  · exact reject case17 case17Ok (by intro q h; exact (List.not_mem_nil h).elim) (by intro q h; simp only [case17, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> assumption)

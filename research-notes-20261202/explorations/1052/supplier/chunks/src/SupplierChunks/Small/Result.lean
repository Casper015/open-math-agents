import SupplierChunks.Small.Support
import SupplierChunks.Small.Impossible
import SupplierChunks.Small.Case01
import SupplierChunks.Small.Case02
import SupplierChunks.Small.Case03
import SupplierChunks.Small.Case04
import SupplierChunks.Small.Case05
import SupplierChunks.Small.Case06
import SupplierChunks.Small.Case07
import SupplierChunks.Small.Case08
import SupplierChunks.Small.Case09
import SupplierChunks.Small.Case10


open OMA.Supplier139Shared (Rules)
open OMA.Surviving139
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem OMA.case139_supplier_split (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (hn5 : 5 ∣ n) (he4 : 4 ∣ n.factorization 17) (hn139 : 139 ∣ n)
    (ha : 20 ≤ padicValNat 2 n)
    (five : ∀ p ∈ ({31,61,67,127,271} : Finset ℕ), p ∣ n) :
    277 ∣ n ∨ (541 ∣ n ∧ 577 ∣ n) := by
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
  have base := baseList R f5 f139
  have reject := impossible R (padicValNat 2 n) (n.factorization 17) ha he E base
  have h31 := put 31 (by decide) (five 31 (by decide)) (by decide) (by decide)
  have h61 := put 61 (by decide) (five 61 (by decide)) (by decide) (by decide)
  have h67 := put 67 (by decide) (five 67 (by decide)) (by decide) (by decide)
  have h127 := put 127 (by decide) (five 127 (by decide)) (by decide) (by decide)
  have h271 := put 271 (by decide) (five 271 (by decide)) (by decide) (by decide)
  have unput (q : ℕ) (h : q ∈ P) : q ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1)
  by_cases h277 : 277 ∈ P
  · exact Or.inl (unput 277 h277)
  right
  have h541 : 541 ∈ P := by
    by_contra absent541
    by_cases h487 : 487 ∈ P
    · by_cases h577 : 577 ∈ P
      · by_cases h1087 : 1087 ∈ P
        · by_cases h1153 : 1153 ∈ P
          · by_cases h2143 : 2143 ∈ P
            · by_cases h2311 : 2311 ∈ P
              · by_cases h4447 : 4447 ∈ P
                · exact reject ban277and541Y487Y577Y1087Y1153Y2143Y2311Y4447 ban277and541Y487Y577Y1087Y1153Y2143Y2311Y4447Ok (by intro q h; simp only [ban277and541Y487Y577Y1087Y1153Y2143Y2311Y4447, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> assumption) (by intro q h; simp only [ban277and541Y487Y577Y1087Y1153Y2143Y2311Y4447, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> assumption)
                · exact reject ban277and541Y487Y577Y1087Y1153Y2143Y2311N4447 ban277and541Y487Y577Y1087Y1153Y2143Y2311N4447Ok (by intro q h; simp only [ban277and541Y487Y577Y1087Y1153Y2143Y2311N4447, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> assumption) (by intro q h; simp only [ban277and541Y487Y577Y1087Y1153Y2143Y2311N4447, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> assumption)
              · exact reject ban277and541Y487Y577Y1087Y1153Y2143N2311 ban277and541Y487Y577Y1087Y1153Y2143N2311Ok (by intro q h; simp only [ban277and541Y487Y577Y1087Y1153Y2143N2311, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> assumption) (by intro q h; simp only [ban277and541Y487Y577Y1087Y1153Y2143N2311, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> assumption)
            · exact reject ban277and541Y487Y577Y1087Y1153N2143 ban277and541Y487Y577Y1087Y1153N2143Ok (by intro q h; simp only [ban277and541Y487Y577Y1087Y1153N2143, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> assumption) (by intro q h; simp only [ban277and541Y487Y577Y1087Y1153N2143, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> assumption)
          · exact reject ban277and541Y487Y577Y1087N1153 ban277and541Y487Y577Y1087N1153Ok (by intro q h; simp only [ban277and541Y487Y577Y1087N1153, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> assumption) (by intro q h; simp only [ban277and541Y487Y577Y1087N1153, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> assumption)
        · exact reject ban277and541Y487Y577N1087 ban277and541Y487Y577N1087Ok (by intro q h; simp only [ban277and541Y487Y577N1087, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> assumption) (by intro q h; simp only [ban277and541Y487Y577N1087, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> assumption)
      · exact reject ban277and541Y487N577 ban277and541Y487N577Ok (by intro q h; simp only [ban277and541Y487N577, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> assumption) (by intro q h; simp only [ban277and541Y487N577, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> assumption)
    · exact reject ban277and541N487 ban277and541N487Ok (by intro q h; simp only [ban277and541N487, List.mem_cons, List.not_mem_nil, or_false] at h; subst q; assumption) (by intro q h; simp only [ban277and541N487, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> assumption)
  have h577 : 577 ∈ P := by
    by_contra absent577
    by_cases h487 : 487 ∈ P
    · exact reject ban277and577Y487 ban277and577Y487Ok (by intro q h; simp only [ban277and577Y487, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> assumption) (by intro q h; simp only [ban277and577Y487, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> assumption)
    · exact reject ban277and577N487 ban277and577N487Ok (by intro q h; simp only [ban277and577N487, List.mem_cons, List.not_mem_nil, or_false] at h; subst q; assumption) (by intro q h; simp only [ban277and577N487, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> assumption)
  exact ⟨unput 541 h541, unput 577 h577⟩

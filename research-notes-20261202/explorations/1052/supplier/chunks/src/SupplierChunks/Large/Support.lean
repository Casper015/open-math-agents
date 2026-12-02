import SupplierChunks.Shared.Types
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H3_R1
import SupplierChunks.Large.SmoothCover
import SupplierChunks.Large.AllPrimeRows
import SupplierChunks.Large.AllowedBases

namespace OMA.ThirdSupplier139
open OMA.Supplier139Shared
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem baseList {P : Finset ℕ} (R : Rules P) (h5 : 5 ∈ P) (h139 : 139 ∈ P)
    (h61 : 61 ∈ P) (n277 : 277 ∉ P) (n487 : 487 ∉ P) :
    ∀ p ∈ P, p < 15000000 → p ∈ universe139 := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hlt
    by_cases five : p = 5
    · subst p; decide
    by_cases big : p = 139
    · subst p; decide
    by_cases mid : p = 61
    · subst p; decide
    have allowed : ∀ q, q.Prime → q ∣ p+1 → q ∈ multipliers := by
      intro q hq hd
      by_cases two : q = 2
      · subst q; decide
      by_cases sev : q = 17
      · subst q; decide
      have qP := R.closed q hq two sev p hp hd
      have size := two_mul_le hq two (R.prime p hp).1 (R.prime p hp).2 hd
      have q2 := hq.two_le
      have small := ih q (by omega) qP (by omega)

      apply allowedBases q small
      · rintro rfl; exact five (R.unique 3 hq two sev p hp 5 h5 hd (by decide))
      · rintro rfl; exact big (R.unique 5 hq two sev p hp 139 h139 hd (by decide))
      · rintro rfl; exact big (R.unique 7 hq two sev p hp 139 h139 hd (by decide))
      · rintro rfl; exact mid (R.unique 31 hq two sev p hp 61 h61 hd (by decide))
      · rintro rfl; exact n277 qP
      · rintro rfl; exact n487 qP
    have mem := smoothCover (Nat.succ_pos p) (by omega) allowed
    simpa using primeRow mem (show (p+1-1).Prime by simpa using (R.prime p hp).1)

end OMA.ThirdSupplier139

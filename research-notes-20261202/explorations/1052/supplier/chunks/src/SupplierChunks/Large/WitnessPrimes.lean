import SupplierChunks.Large.CutSpec
import SupplierChunks.Large.WitnessPrimes00
import SupplierChunks.Large.WitnessPrimes01
import SupplierChunks.Large.WitnessPrimes02
import SupplierChunks.Large.WitnessPrimes03
import SupplierChunks.Large.WitnessPrimes04
import SupplierChunks.Large.WitnessPrimes05
import SupplierChunks.Large.WitnessPrimes06
import SupplierChunks.Large.WitnessPrimes07
import SupplierChunks.Large.WitnessPrimes08
import SupplierChunks.Large.WitnessPrimes09
import SupplierChunks.Large.WitnessPrimes10
import SupplierChunks.Large.WitnessPrimes11
import SupplierChunks.Large.WitnessPrimes12
import SupplierChunks.Large.WitnessPrimes13
import SupplierChunks.Large.WitnessPrimes14

namespace OMA.ThirdSupplier139

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem witnessPrime {q : ℕ} (h : q ∈ witnessPrimes) : q.Prime := by
  have eq : witnessPrimes = primeGroup0 ++ (primeGroup1 ++ (primeGroup2 ++ (primeGroup3 ++ (primeGroup4 ++ (primeGroup5 ++ (primeGroup6 ++ (primeGroup7 ++ (primeGroup8 ++ (primeGroup9 ++ (primeGroup10 ++ (primeGroup11 ++ (primeGroup12 ++ (primeGroup13 ++ (primeGroup14)))))))))))))) := by decide +kernel
  rw [eq] at h
  simp only [List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact primeGroup0Ok h
  · exact primeGroup1Ok h
  · exact primeGroup2Ok h
  · exact primeGroup3Ok h
  · exact primeGroup4Ok h
  · exact primeGroup5Ok h
  · exact primeGroup6Ok h
  · exact primeGroup7Ok h
  · exact primeGroup8Ok h
  · exact primeGroup9Ok h
  · exact primeGroup10Ok h
  · exact primeGroup11Ok h
  · exact primeGroup12Ok h
  · exact primeGroup13Ok h
  · exact primeGroup14Ok h

end OMA.ThirdSupplier139

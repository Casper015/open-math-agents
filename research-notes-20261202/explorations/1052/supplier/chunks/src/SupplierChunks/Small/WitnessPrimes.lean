import SupplierChunks.Small.CutSpec
import SupplierChunks.Small.WitnessPrimes00
import SupplierChunks.Small.WitnessPrimes01
import SupplierChunks.Small.WitnessPrimes02
import SupplierChunks.Small.WitnessPrimes03
import SupplierChunks.Small.WitnessPrimes04
import SupplierChunks.Small.WitnessPrimes05

namespace OMA.Surviving139

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem witnessPrime {q : ℕ} (h : q ∈ witnessPrimes) : q.Prime := by
  have eq : witnessPrimes = primeGroup0 ++ (primeGroup1 ++ (primeGroup2 ++ (primeGroup3 ++ (primeGroup4 ++ (primeGroup5))))) := by decide +kernel
  rw [eq] at h
  simp only [List.mem_append] at h
  rcases h with h | h | h | h | h | h
  · exact primeGroup0Ok h
  · exact primeGroup1Ok h
  · exact primeGroup2Ok h
  · exact primeGroup3Ok h
  · exact primeGroup4Ok h
  · exact primeGroup5Ok h

end OMA.Surviving139

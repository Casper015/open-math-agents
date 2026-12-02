import SupplierChunks.Large.PrimeRows00
import SupplierChunks.Large.PrimeRows01
import SupplierChunks.Large.PrimeRows02
import SupplierChunks.Large.PrimeRows03
import SupplierChunks.Large.PrimeRows04
import SupplierChunks.Large.PrimeRows05
import SupplierChunks.Large.PrimeRows06
import SupplierChunks.Large.PrimeRows07
import SupplierChunks.Large.PrimeRows08
import SupplierChunks.Large.PrimeRows09
import SupplierChunks.Large.PrimeRows10
import SupplierChunks.Large.PrimeRows11
import SupplierChunks.Large.PrimeRows12
import SupplierChunks.Large.PrimeRows13
import SupplierChunks.Large.PrimeRows14
import SupplierChunks.Large.PrimeRows15
import SupplierChunks.Large.PrimeRows16
import SupplierChunks.Large.PrimeRows17
import SupplierChunks.Large.Table

namespace OMA.ThirdSupplier139

theorem primeRow {v : ℕ} (h : v ∈ smoothValues) (hp : (v-1).Prime) : v-1 ∈ universe139 := by
  simp only [smoothValues, blocks, List.flatMap_append, List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact rows0 h hp
  · exact rows1 h hp
  · exact rows2 h hp
  · exact rows3 h hp
  · exact rows4 h hp
  · exact rows5 h hp
  · exact rows6 h hp
  · exact rows7 h hp
  · exact rows8 h hp
  · exact rows9 h hp
  · exact rows10 h hp
  · exact rows11 h hp
  · exact rows12 h hp
  · exact rows13 h hp
  · exact rows14 h hp
  · exact rows15 h hp
  · exact rows16 h hp
  · exact rows17 h hp

end OMA.ThirdSupplier139

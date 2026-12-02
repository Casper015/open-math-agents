import SupplierChunks.Small.PrimeRows00
import SupplierChunks.Small.PrimeRows01
import SupplierChunks.Small.PrimeRows02
import SupplierChunks.Small.PrimeRows03
import SupplierChunks.Small.PrimeRows04
import SupplierChunks.Small.Table

namespace OMA.Surviving139

theorem primeRow {v : ℕ} (h : v ∈ smoothValues) (hp : (v-1).Prime) : v-1 ∈ universe139 := by
  simp only [smoothValues, blocks, List.flatMap_append, List.mem_append] at h
  rcases h with h | h | h | h | h
  · exact rows0 h hp
  · exact rows1 h hp
  · exact rows2 h hp
  · exact rows3 h hp
  · exact rows4 h hp

end OMA.Surviving139

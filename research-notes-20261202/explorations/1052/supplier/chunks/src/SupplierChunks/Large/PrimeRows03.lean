import SupplierChunks.Large.Values03
import SupplierChunks.Large.Universe
import SupplierChunks.Shared.PrimeRows

namespace OMA.ThirdSupplier139

def factors3 : List ℕ := [3, 3, 5, 3, 281, 3, 3, 23, 7, 3, 7, 3, 3, 3, 2, 3, 5, 449, 3, 3, 5, 3, 3, 43, 2, 61, 3, 2, 0, 2, 11, 3, 5, 5, 7, 3, 2, 3, 7, 5, 3, 29, 2, 0, 3, 13, 3, 3, 257, 3, 2, 2, 5, 2, 2, 2, 3, 3, 31, 5, 3, 5, 2, 3, 383, 2, 7, 3, 3, 3, 2, 0, 2, 7, 2, 3, 2, 2, 7, 277, 2, 3, 5, 5, 3, 2, 2, 3, 2, 0, 3, 3, 13, 3, 2, 0, 3, 2, 97, 3, 2, 0, 2, 2, 2, 2, 5, 3, 2, 0, 2, 3, 7, 277, 5, 3, 2, 0, 2, 0, 19, 3, 2, 3, 2, 0, 3, 7, 3, 2, 0, 2, 2, 3, 5, 3, 3, 3, 5, 19, 2, 0, 3, 3, 2, 0, 3, 5, 67, 2, 0, 3, 2, 3, 2, 0, 5, 3, 5, 3, 29, 2, 59, 3, 11, 2, 2, 0, 3, 113, 131, 227, 3, 11, 2, 3, 3, 2, 5, 3, 7, 2, 3, 5, 3, 3, 5, 3, 2, 0, 5, 3]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem rows3 {v : ℕ} (hv : v ∈ segment3.flatMap Prod.snd) (hp : (v-1).Prime) : v-1 ∈ universe139 :=
  OMA.Supplier139Shared.primeRows_sound universe139 (segment3.flatMap Prod.snd) factors3
    (by decide +kernel) (by decide +kernel) hv hp

end OMA.ThirdSupplier139

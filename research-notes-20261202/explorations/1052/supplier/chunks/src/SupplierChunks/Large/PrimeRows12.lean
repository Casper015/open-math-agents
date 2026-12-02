import SupplierChunks.Large.Values12
import SupplierChunks.Large.Universe
import SupplierChunks.Shared.PrimeRows

namespace OMA.ThirdSupplier139

def factors12 : List ℕ := [11, 19, 3, 3, 2237, 3, 5, 5, 3, 2, 19, 2, 5, 3, 3, 29, 2, 0, 3, 3, 3, 19, 7, 11, 3, 3, 101, 2, 2, 2, 5, 2, 2, 109, 3, 2, 2, 2, 2, 149, 5, 5, 2, 0, 3, 2, 3, 7, 2, 1549, 19, 3, 3, 13, 7, 3, 11, 5, 3, 2, 0, 3, 2, 59, 3, 3, 1231, 2, 3, 2, 5, 3, 2, 2, 3, 557, 3, 83, 5, 2, 71, 3, 2, 3, 2, 2, 5, 2, 2, 3, 3, 3, 7, 2, 7, 5, 179, 3, 2, 5, 2, 0, 3, 2, 2, 0, 3, 3, 5, 2, 2, 2, 13, 2, 3, 1429, 5, 59, 3, 2, 0, 2, 2, 2, 0, 2, 3, 2, 0, 2, 3, 53, 2, 3, 2, 2, 2, 2, 3, 13, 2, 3, 2, 0, 23, 3, 7, 5, 5, 3, 7, 3, 17, 2, 3, 3, 5, 3, 11, 3, 2, 0, 3, 5, 7, 3, 2, 2, 2, 5, 3, 7, 3, 59, 7, 2647, 3, 17, 3, 3, 2, 3, 2, 0, 2, 3, 2, 47, 439, 2, 13, 3]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem rows12 {v : ℕ} (hv : v ∈ segment12.flatMap Prod.snd) (hp : (v-1).Prime) : v-1 ∈ universe139 :=
  OMA.Supplier139Shared.primeRows_sound universe139 (segment12.flatMap Prod.snd) factors12
    (by decide +kernel) (by decide +kernel) hv hp

end OMA.ThirdSupplier139

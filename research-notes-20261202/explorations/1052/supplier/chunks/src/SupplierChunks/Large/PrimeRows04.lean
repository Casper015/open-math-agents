import SupplierChunks.Large.Values04
import SupplierChunks.Large.Universe
import SupplierChunks.Shared.PrimeRows

namespace OMA.ThirdSupplier139

def factors4 : List ℕ := [5, 3, 3, 71, 3, 13, 3, 2, 0, 3, 2, 3, 2, 0, 7, 3, 2, 11, 2, 3, 3, 2, 0, 2, 3, 5, 2, 17, 3, 5, 3, 47, 5, 3, 2, 3, 7, 3, 433, 37, 11, 7, 7, 3, 2, 3, 103, 7, 3, 5, 5, 2, 3, 2, 7, 3, 47, 139, 3, 2, 11, 2, 3, 2, 0, 2, 3, 3, 3, 107, 127, 97, 2, 3, 3, 5, 3, 5, 3, 2, 0, 3, 13, 251, 3, 7, 73, 2, 19, 3, 2, 2, 3, 3, 2, 5, 2, 0, 5, 3, 3, 7, 3, 3, 59, 2, 3, 2, 2, 3, 3, 13, 2, 2, 0, 5, 7, 3, 2, 7, 2, 3, 3, 5, 2, 2, 2, 2, 0, 5, 2, 3, 3, 2, 3, 433, 2, 3, 3, 5, 5, 3, 19, 7, 3, 2, 0, 5, 3, 7, 2, 5, 3, 2, 0, 2, 2, 0, 3, 29, 7, 3, 3, 2, 3, 2, 2, 0, 2, 0, 3, 2, 167, 2, 7, 3, 2, 7, 2, 2, 0, 3, 2, 3, 3, 5, 5, 3, 5, 3, 3, 967]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem rows4 {v : ℕ} (hv : v ∈ segment4.flatMap Prod.snd) (hp : (v-1).Prime) : v-1 ∈ universe139 :=
  OMA.Supplier139Shared.primeRows_sound universe139 (segment4.flatMap Prod.snd) factors4
    (by decide +kernel) (by decide +kernel) hv hp

end OMA.ThirdSupplier139

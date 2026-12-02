import SupplierChunks.Large.Values16
import SupplierChunks.Large.Universe
import SupplierChunks.Shared.PrimeRows

namespace OMA.ThirdSupplier139

def factors16 : List ℕ := [2, 241, 3, 7, 5, 83, 19, 3, 2, 7, 3, 5, 5, 3, 2, 0, 11, 3, 47, 3, 3, 2, 5, 2, 3, 2, 0, 3, 2, 2, 3, 7, 2, 577, 3, 3, 2, 2, 2, 3, 5, 1249, 3, 3, 2, 0, 2, 2, 0, 3, 3, 11, 2, 2, 83, 5, 2, 3, 2, 0, 37, 2, 0, 2, 0, 3, 5, 3, 3, 67, 3, 3, 11, 3, 3, 2, 173, 53, 3, 113, 3, 3, 5, 2, 89, 3, 3, 3, 5, 2, 5, 3, 2, 0, 3, 491, 2, 0, 11, 3, 3, 3, 1481, 5, 3, 2, 5, 2, 0, 1237, 3, 2, 3, 2, 3, 3, 2, 0, 2, 2, 2, 67, 2, 31, 2, 2, 3, 5, 2, 3, 3, 3, 11, 3, 499, 2, 2, 0, 5, 3, 587, 3, 2, 3, 7, 29, 3, 3, 11, 2, 3, 2, 3, 419, 5, 3, 3109, 29, 3, 11, 37, 3, 2, 23, 5, 727, 3, 2, 2, 71, 2, 2, 13, 2, 2, 2, 5, 11, 3, 2, 2, 5, 3, 2, 3, 2, 3, 3, 2, 0, 2, 3]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem rows16 {v : ℕ} (hv : v ∈ segment16.flatMap Prod.snd) (hp : (v-1).Prime) : v-1 ∈ universe139 :=
  OMA.Supplier139Shared.primeRows_sound universe139 (segment16.flatMap Prod.snd) factors16
    (by decide +kernel) (by decide +kernel) hv hp

end OMA.ThirdSupplier139

import SupplierChunks.Large.Values15
import SupplierChunks.Large.Universe
import SupplierChunks.Shared.PrimeRows

namespace OMA.ThirdSupplier139

def factors15 : List ℕ := [3, 7, 2, 0, 3, 2, 0, 3, 3, 2, 0, 3, 3, 5, 3, 11, 2, 79, 599, 41, 7, 283, 3, 11, 479, 3, 2, 2, 3, 3, 5, 3, 11, 2, 103, 31, 3, 5, 3, 2, 2, 59, 19, 3, 7, 5, 3, 2, 0, 167, 53, 3, 11, 2, 2, 0, 3, 3, 23, 2, 2, 0, 11, 3, 2, 0, 2, 5, 7, 503, 3, 2, 2, 2, 2, 37, 2, 3, 2, 5, 3, 2, 2, 0, 2, 3, 2, 11, 43, 11, 2, 3, 2, 2, 0, 2, 0, 7, 3, 2, 5, 3, 3, 7, 3, 5, 2, 2, 3, 1439, 3, 3, 5, 11, 5, 3, 5, 2, 0, 3, 2, 2, 7, 3, 3, 719, 2, 0, 3, 5, 59, 3, 3, 19, 2, 7, 3, 2, 3, 5, 3, 11, 5, 2, 13, 7, 3, 11, 2, 0, 3, 2, 2, 5, 5, 2, 2, 0, 3, 2, 3, 2, 5, 2, 3, 2, 53, 3, 2, 3, 5, 3, 2, 2267, 2, 5, 2, 0, 3, 5, 3, 3, 2, 3, 2, 0, 2, 5, 3, 3, 2, 0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem rows15 {v : ℕ} (hv : v ∈ segment15.flatMap Prod.snd) (hp : (v-1).Prime) : v-1 ∈ universe139 :=
  OMA.Supplier139Shared.primeRows_sound universe139 (segment15.flatMap Prod.snd) factors15
    (by decide +kernel) (by decide +kernel) hv hp

end OMA.ThirdSupplier139

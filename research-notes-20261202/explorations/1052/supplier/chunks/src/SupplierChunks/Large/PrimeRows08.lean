import SupplierChunks.Large.Values08
import SupplierChunks.Large.Universe
import SupplierChunks.Shared.PrimeRows

namespace OMA.ThirdSupplier139

def factors8 : List ℕ := [0, 7, 3, 13, 11, 113, 3, 2, 2, 11, 3, 5, 1091, 3, 3, 2, 0, 3, 5, 3, 3, 2, 3, 2, 0, 3, 71, 5, 523, 2, 5, 5, 3, 3, 2, 0, 2, 5, 7, 3, 277, 3, 29, 11, 3, 17, 11, 3, 7, 19, 3, 2, 2, 0, 5, 3, 7, 31, 3, 3, 3, 5, 2, 5, 3, 2, 5, 3, 3, 2, 2, 7, 3, 17, 2, 2, 0, 2, 0, 3, 3, 3, 5, 5, 3, 2, 3, 3, 7, 2, 2, 2, 0, 2, 13, 3, 397, 3, 2, 2, 2, 2, 3, 5, 53, 2, 0, 3, 2, 3, 821, 7, 3, 2, 19, 13, 3, 31, 7, 199, 3, 3, 7, 3, 5, 2, 3, 3, 3, 13, 2, 3, 2, 3, 2, 0, 3, 2, 3, 3, 5, 67, 2, 1103, 5, 5, 2, 3, 3, 2, 2, 0, 3, 3, 11, 13, 3, 2, 3, 3, 7, 2, 2, 0, 7, 3, 2, 0, 5, 31, 3, 3, 3, 1117, 379, 3, 2, 2, 5, 3, 2, 3, 2, 0, 13, 3, 2, 3, 5, 2, 2, 2]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem rows8 {v : ℕ} (hv : v ∈ segment8.flatMap Prod.snd) (hp : (v-1).Prime) : v-1 ∈ universe139 :=
  OMA.Supplier139Shared.primeRows_sound universe139 (segment8.flatMap Prod.snd) factors8
    (by decide +kernel) (by decide +kernel) hv hp

end OMA.ThirdSupplier139

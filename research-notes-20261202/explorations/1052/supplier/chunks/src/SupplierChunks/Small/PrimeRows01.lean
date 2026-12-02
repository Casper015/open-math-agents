import SupplierChunks.Small.Values01
import SupplierChunks.Small.Universe
import SupplierChunks.Shared.PrimeRows

namespace OMA.Surviving139

def factors1 : List ℕ := [2, 7, 2, 0, 3, 2, 0, 2, 0, 2, 0, 3, 5, 3, 83, 3, 5, 3, 59, 2, 5, 2, 3, 2, 0, 3, 2, 3, 47, 3, 5, 2, 53, 2, 13, 3, 2, 31, 7, 7, 3, 13, 3, 3, 3, 7, 3, 3, 13, 2, 2, 5, 3, 5, 3, 2, 0, 2, 19, 3, 2, 2, 0, 3, 2, 0, 3, 37, 2, 2, 0, 3, 7, 3, 2, 5, 5, 3, 2, 2, 2, 3, 43, 2, 17, 2, 109, 3, 2, 5, 3, 7, 5, 3, 5, 3, 7, 3, 2, 0, 3, 5, 3, 19, 3, 5, 3, 2, 2, 0, 3, 2, 3, 5, 181, 3, 7, 2, 7, 5, 2, 3, 2, 0, 3, 17, 3, 3, 2, 3, 29, 47, 3, 3, 3, 2, 0, 3, 2, 2, 0, 2, 0, 5, 3, 2, 0, 7, 3, 2, 2, 2, 0, 5, 2, 3, 5, 3, 5, 7, 3, 2, 83, 3, 2, 0, 2, 2, 0, 2, 5, 3, 2, 2, 0, 137, 3, 5, 3, 3, 23, 3, 7, 3, 71, 2, 0, 3, 2, 3, 7, 2]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem rows1 {v : ℕ} (hv : v ∈ segment1.flatMap Prod.snd) (hp : (v-1).Prime) : v-1 ∈ universe139 :=
  OMA.Supplier139Shared.primeRows_sound universe139 (segment1.flatMap Prod.snd) factors1
    (by decide +kernel) (by decide +kernel) hv hp

end OMA.Surviving139

import SupplierChunks.Large.Values01
import SupplierChunks.Large.Universe
import SupplierChunks.Shared.PrimeRows

namespace OMA.ThirdSupplier139

def factors1 : List ℕ := [0, 3, 5, 181, 3, 7, 2, 7, 2, 3, 3, 3, 3, 2, 0, 2, 2, 0, 5, 3, 2, 0, 7, 3, 2, 2, 0, 5, 3, 5, 7, 3, 2, 0, 2, 2, 0, 2, 5, 3, 2, 2, 0, 137, 3, 5, 3, 3, 23, 3, 7, 3, 71, 3, 2, 7, 17, 2, 5, 3, 5, 2, 3, 2, 3, 3, 5, 3, 149, 7, 3, 2, 2, 0, 3, 7, 3, 3, 7, 3, 13, 3, 2, 3, 7, 29, 2, 0, 5, 5, 3, 2, 17, 5, 3, 3, 2, 0, 173, 3, 2, 3, 179, 2, 2, 0, 107, 3, 3, 2, 0, 3, 3, 2, 0, 2, 0, 3, 2, 0, 5, 3, 2, 3, 3, 5, 2, 5, 2, 2, 29, 3, 3, 11, 3, 5, 5, 3, 7, 3, 2, 0, 3, 11, 2, 2, 0, 2, 3, 2, 2, 3, 2, 0, 3, 2, 13, 3, 2, 3, 2, 0, 2, 2, 0, 2, 2, 23, 41, 3, 5, 3, 3, 11, 3, 5, 3, 7, 3, 2, 2, 2, 0, 7, 3, 2, 0, 2, 3, 2, 0, 13]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem rows1 {v : ℕ} (hv : v ∈ segment1.flatMap Prod.snd) (hp : (v-1).Prime) : v-1 ∈ universe139 :=
  OMA.Supplier139Shared.primeRows_sound universe139 (segment1.flatMap Prod.snd) factors1
    (by decide +kernel) (by decide +kernel) hv hp

end OMA.ThirdSupplier139

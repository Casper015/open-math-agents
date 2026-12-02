import SupplierChunks.Small.Values00
import SupplierChunks.Small.Universe
import SupplierChunks.Shared.PrimeRows

namespace OMA.Surviving139

def factors0 : List ℕ := [0, 0, 0, 0, 3, 2, 2, 0, 3, 2, 0, 3, 2, 0, 11, 3, 2, 0, 7, 3, 2, 3, 13, 11, 3, 3, 2, 0, 2, 0, 2, 2, 0, 3, 3, 7, 2, 5, 2, 0, 3, 7, 3, 2, 0, 2, 7, 3, 2, 0, 5, 3, 2, 3, 3, 23, 3, 2, 0, 3, 11, 2, 2, 0, 3, 2, 17, 3, 2, 0, 7, 3, 3, 23, 3, 2, 7, 2, 0, 2, 3, 11, 41, 3, 5, 3, 3, 5, 3, 2, 0, 2, 2, 19, 3, 5, 47, 3, 2, 3, 2, 0, 17, 2, 3, 11, 2, 0, 3, 5, 3, 2, 3, 2, 0, 3, 3, 19, 3, 2, 0, 2, 5, 2, 3, 5, 2, 0, 3, 2, 3, 2, 7, 3, 2, 0, 2, 3, 3, 37, 2, 0, 2, 0, 2, 0, 3, 3, 11, 2, 0, 2, 3, 5, 3, 2, 2, 0, 2, 2, 3, 5, 2, 7, 5, 17, 3, 13, 5, 3, 2, 0, 2, 0, 3, 2, 47, 3, 2, 3, 23, 3, 2, 0, 3, 7, 2, 3, 13, 2, 3, 3]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem rows0 {v : ℕ} (hv : v ∈ segment0.flatMap Prod.snd) (hp : (v-1).Prime) : v-1 ∈ universe139 :=
  OMA.Supplier139Shared.primeRows_sound universe139 (segment0.flatMap Prod.snd) factors0
    (by decide +kernel) (by decide +kernel) hv hp

end OMA.Surviving139

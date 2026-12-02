import SupplierChunks.Small.Values03
import SupplierChunks.Small.Universe
import SupplierChunks.Shared.PrimeRows

namespace OMA.Surviving139

def factors3 : List ℕ := [2, 11, 3, 2, 7, 3, 2, 0, 7, 41, 3, 7, 3, 5, 3, 3, 11, 2, 5, 3, 11, 3, 2, 3, 7, 5, 3, 2, 0, 7, 3, 149, 2, 131, 5, 3, 7, 3, 2, 0, 3, 2, 3, 2, 2, 2, 0, 7, 3, 2, 0, 2, 2, 3, 2, 0, 31, 13, 2, 0, 3, 37, 5, 3, 5, 5, 3, 2, 2, 3, 2, 11, 3, 2, 3, 3, 2, 3, 11, 3, 2, 7, 5, 5, 3, 109, 3, 3, 3, 5, 3, 2, 0, 3, 2, 2, 3, 17, 2, 3, 5, 13, 2, 0, 3, 3, 89, 3, 5, 2, 2, 3, 5, 3, 2, 5, 3, 2, 3, 11, 3, 2, 0, 5, 3, 11, 5, 3, 7, 2, 0, 317, 3, 2, 3, 5, 2, 2, 0, 2, 11, 3, 2, 379, 3, 7, 2, 2, 5, 3, 3, 5, 113, 2, 0, 11, 3, 2, 2, 3, 17, 2, 3, 7, 3, 3, 2, 0, 5, 3, 2, 0, 3, 3, 7, 3, 29, 13, 3, 79, 3, 2, 0, 3, 2, 29, 13, 2, 23, 3, 3, 2]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem rows3 {v : ℕ} (hv : v ∈ segment3.flatMap Prod.snd) (hp : (v-1).Prime) : v-1 ∈ universe139 :=
  OMA.Supplier139Shared.primeRows_sound universe139 (segment3.flatMap Prod.snd) factors3
    (by decide +kernel) (by decide +kernel) hv hp

end OMA.Surviving139

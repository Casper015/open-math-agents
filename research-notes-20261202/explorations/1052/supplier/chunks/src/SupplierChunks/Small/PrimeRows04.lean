import SupplierChunks.Small.Values04
import SupplierChunks.Small.Universe
import SupplierChunks.Shared.PrimeRows

namespace OMA.Surviving139

def factors4 : List ℕ := [2, 3, 43, 2, 3, 2, 0, 3, 2, 0, 7, 239, 3, 2, 7, 2, 2, 13, 3, 2, 0, 2, 3, 167, 7, 3, 2, 2, 5, 2, 5, 2, 0, 3, 2, 7]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem rows4 {v : ℕ} (hv : v ∈ segment4.flatMap Prod.snd) (hp : (v-1).Prime) : v-1 ∈ universe139 :=
  OMA.Supplier139Shared.primeRows_sound universe139 (segment4.flatMap Prod.snd) factors4
    (by decide +kernel) (by decide +kernel) hv hp

end OMA.Surviving139

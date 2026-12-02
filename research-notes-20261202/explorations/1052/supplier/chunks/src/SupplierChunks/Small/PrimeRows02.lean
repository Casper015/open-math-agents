import SupplierChunks.Small.Values02
import SupplierChunks.Small.Universe
import SupplierChunks.Shared.PrimeRows

namespace OMA.Surviving139

def factors2 : List ℕ := [17, 2, 5, 3, 5, 2, 3, 2, 2, 19, 3, 2, 0, 3, 2, 2, 11, 2, 0, 3, 5, 3, 2, 3, 5, 3, 5, 3, 149, 7, 3, 2, 0, 3, 2, 5, 3, 2, 0, 3, 2, 0, 3, 2, 2, 0, 3, 7, 2, 0, 101, 3, 3, 7, 3, 13, 3, 3, 2, 3, 7, 2, 2, 5, 3, 2, 0, 2, 3, 7, 79, 19, 2, 2, 0, 3, 3, 2, 29, 2, 0, 5, 5, 3, 5, 2, 17, 71, 3, 5, 3, 3, 2, 0, 173, 3, 2, 3, 179, 2, 7, 2, 0, 107, 3, 2, 3, 3, 7, 3, 2, 0, 3, 3, 2, 0, 5, 3, 2, 2, 0, 2, 0, 3, 2, 0, 5, 3, 2, 3, 3, 5, 2, 2, 5, 2, 2, 29, 3, 3, 11, 3, 5, 5, 3, 7, 3, 2, 0, 3, 19, 3, 11, 2, 2, 2, 0, 59, 2, 3, 2, 2, 5, 2, 3, 2, 0, 3, 2, 13, 3, 2, 3, 2, 0, 2, 2, 2, 0, 2, 2, 2, 0, 3, 2, 23, 7, 3, 5, 11, 73, 3]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem rows2 {v : ℕ} (hv : v ∈ segment2.flatMap Prod.snd) (hp : (v-1).Prime) : v-1 ∈ universe139 :=
  OMA.Supplier139Shared.primeRows_sound universe139 (segment2.flatMap Prod.snd) factors2
    (by decide +kernel) (by decide +kernel) hv hp

end OMA.Surviving139

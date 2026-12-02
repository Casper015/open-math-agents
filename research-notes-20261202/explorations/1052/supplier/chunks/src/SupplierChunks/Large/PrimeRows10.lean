import SupplierChunks.Large.Values10
import SupplierChunks.Large.Universe
import SupplierChunks.Shared.PrimeRows

namespace OMA.ThirdSupplier139

def factors10 : List ℕ := [2, 7, 3, 3, 17, 2, 2, 43, 3, 2, 0, 3, 2, 2, 0, 223, 3, 5, 5, 3, 83, 3, 3, 7, 5, 3, 2, 5, 7, 5, 3, 1279, 19, 3, 2, 97, 5, 3, 3, 2, 5, 5, 3, 2, 0, 2, 19, 5, 3, 2, 2, 3, 3, 3, 3, 5, 3, 2, 0, 2, 5, 3, 3, 11, 3, 59, 2, 2, 2, 5, 2, 2, 223, 2, 23, 2, 3, 3, 3, 3, 23, 5, 2, 0, 3, 3, 3, 5, 2, 5, 3, 17, 3, 2, 2, 3, 2, 0, 2, 3, 229, 3, 5, 2, 5, 3, 1699, 3, 11, 7, 5, 3, 7, 3, 5, 3, 2, 0, 7, 3, 313, 3, 5, 3, 2, 0, 2, 2, 751, 2, 2, 3, 101, 2, 13, 3, 197, 3, 2, 0, 3, 2, 2, 2, 2, 1493, 3, 2, 17, 19, 7, 2, 3, 3, 3, 2, 3, 5, 23, 463, 7, 3, 2, 1301, 3, 2, 5, 5, 3, 3, 2, 3, 23, 2, 3, 5, 17, 3, 1789, 2053, 3, 3, 11, 3, 3, 3, 101, 3, 11, 3, 5, 3]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem rows10 {v : ℕ} (hv : v ∈ segment10.flatMap Prod.snd) (hp : (v-1).Prime) : v-1 ∈ universe139 :=
  OMA.Supplier139Shared.primeRows_sound universe139 (segment10.flatMap Prod.snd) factors10
    (by decide +kernel) (by decide +kernel) hv hp

end OMA.ThirdSupplier139

import SupplierChunks.Large.Values02
import SupplierChunks.Large.Universe
import SupplierChunks.Shared.PrimeRows

namespace OMA.ThirdSupplier139

def factors2 : List ℕ := [2, 0, 3, 3, 109, 3, 3, 3, 5, 2, 0, 3, 2, 3, 5, 13, 2, 0, 3, 3, 89, 3, 5, 2, 3, 5, 5, 3, 2, 3, 11, 2, 0, 5, 3, 7, 2, 0, 317, 3, 2, 379, 3, 7, 2, 2, 5, 3, 3, 5, 113, 2, 0, 11, 3, 2, 17, 2, 3, 7, 3, 3, 2, 0, 5, 3, 2, 0, 3, 3, 7, 3, 29, 13, 3, 79, 3, 13, 23, 3, 2, 2, 3, 43, 3, 2, 0, 7, 239, 3, 2, 7, 2, 2, 13, 3, 2, 0, 2, 3, 167, 7, 3, 2, 2, 5, 2, 0, 3, 2, 7, 2, 7, 3, 2, 3, 157, 2, 3, 2, 0, 13, 3, 89, 3, 5, 3, 5, 2, 0, 5, 5, 3, 3, 2, 0, 11, 3, 2, 3, 2, 2, 0, 43, 3, 3, 2, 2, 0, 3, 2, 0, 2, 2, 7, 2, 3, 2, 0, 2, 2, 19, 2, 0, 3, 5, 3, 5, 17, 2, 0, 3, 3, 5, 3, 11, 5, 3, 5, 3, 2, 3, 223, 2, 3, 3, 5, 2, 11, 5, 3, 5]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem rows2 {v : ℕ} (hv : v ∈ segment2.flatMap Prod.snd) (hp : (v-1).Prime) : v-1 ∈ universe139 :=
  OMA.Supplier139Shared.primeRows_sound universe139 (segment2.flatMap Prod.snd) factors2
    (by decide +kernel) (by decide +kernel) hv hp

end OMA.ThirdSupplier139

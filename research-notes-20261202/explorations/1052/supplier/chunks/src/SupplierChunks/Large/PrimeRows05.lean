import SupplierChunks.Large.Values05
import SupplierChunks.Large.Universe
import SupplierChunks.Shared.PrimeRows

namespace OMA.ThirdSupplier139

def factors5 : List ℕ := [2, 181, 97, 53, 3, 2, 19, 3, 17, 577, 3, 433, 2, 31, 2, 17, 2, 3, 5, 317, 2, 0, 3, 3, 17, 3, 2, 0, 13, 2, 0, 3, 211, 3, 2, 3, 5, 3, 739, 7, 5, 2, 0, 3, 3, 5, 3, 5, 3, 3, 3, 23, 2, 2, 2, 3, 5, 5, 3, 2, 41, 3, 3, 3, 7, 3, 2, 3, 13, 5, 2, 7, 3, 5, 3, 2, 0, 29, 3, 137, 23, 3, 5, 5, 3, 2, 3, 41, 3, 7, 7, 3, 2, 7, 3, 73, 7, 3, 2, 0, 3, 2, 2, 0, 5, 3, 2, 3, 53, 2, 2, 11, 3, 67, 2, 0, 2, 0, 7, 3, 2, 61, 23, 3, 5, 3, 17, 3, 2, 5, 3, 3, 11, 5, 2, 0, 3, 2, 0, 3, 3, 2, 3, 2, 3, 3, 317, 5, 5, 3, 3, 19, 3, 3, 3, 5, 2, 3, 3, 2, 0, 3, 2, 3, 41, 2, 11, 3, 3, 5, 11, 3, 7, 2, 0, 7, 2, 2, 0, 3, 3, 2, 3, 3, 79, 11, 3, 2, 2, 5, 3, 5]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem rows5 {v : ℕ} (hv : v ∈ segment5.flatMap Prod.snd) (hp : (v-1).Prime) : v-1 ∈ universe139 :=
  OMA.Supplier139Shared.primeRows_sound universe139 (segment5.flatMap Prod.snd) factors5
    (by decide +kernel) (by decide +kernel) hv hp

end OMA.ThirdSupplier139

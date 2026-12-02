import SupplierChunks.Large.Values09
import SupplierChunks.Large.Universe
import SupplierChunks.Shared.PrimeRows

namespace OMA.ThirdSupplier139

def factors9 : List ℕ := [0, 3, 3, 11, 2, 5, 3, 7, 5, 3, 7, 2, 7, 2, 3, 7, 3, 3, 2, 0, 2, 3, 2, 2, 7, 3, 3, 3, 2, 0, 2, 3, 5, 2, 829, 2, 3, 2, 127, 3, 3, 2, 0, 2, 2, 2, 3, 2, 3, 31, 2, 3, 107, 3, 3, 5, 2, 3, 3, 109, 2, 0, 3, 2, 41, 2, 107, 3, 7, 3, 5, 3, 2, 41, 2, 0, 3, 7, 3, 3, 2, 0, 3, 53, 7, 317, 3, 11, 3, 2, 3, 13, 2, 5, 3, 5, 5, 13, 3, 2, 0, 3, 2, 53, 113, 3, 5, 2, 11, 3, 3, 41, 5, 71, 5, 3, 5, 5, 3, 2, 3, 41, 3, 5, 3, 7, 2, 0, 3, 5, 3, 2, 7, 2, 5, 5, 3, 83, 3, 3, 2, 13, 3, 2, 0, 2, 2, 0, 19, 13, 67, 3, 7, 3, 2, 89, 3, 2, 0, 3, 37, 2, 3, 131, 3, 97, 3, 7, 2, 2, 173, 7, 3, 19, 3, 2, 7, 3, 5, 2, 0, 3, 2, 7, 89, 3, 7, 3, 2, 2, 37, 3]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem rows9 {v : ℕ} (hv : v ∈ segment9.flatMap Prod.snd) (hp : (v-1).Prime) : v-1 ∈ universe139 :=
  OMA.Supplier139Shared.primeRows_sound universe139 (segment9.flatMap Prod.snd) factors9
    (by decide +kernel) (by decide +kernel) hv hp

end OMA.ThirdSupplier139

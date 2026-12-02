import SupplierChunks.Large.Values06
import SupplierChunks.Large.Universe
import SupplierChunks.Shared.PrimeRows

namespace OMA.ThirdSupplier139

def factors6 : List ℕ := [2, 2, 0, 3, 2, 0, 3, 3, 7, 3, 3, 19, 3, 2, 311, 2, 2, 3, 3, 7, 2, 0, 5, 3, 7, 3, 2, 3, 7, 157, 2, 3, 2, 0, 19, 2, 3, 2, 2, 2, 3, 257, 2, 3, 2, 3, 5, 19, 3, 2, 5, 2, 2, 0, 3, 3, 3, 47, 2, 2, 7, 3, 13, 5, 31, 3, 2, 5, 3, 107, 2, 5, 3, 3, 2, 2, 3, 421, 5, 2, 37, 5, 3, 2, 23, 7, 41, 3, 3, 2, 0, 3, 3, 2, 0, 2, 347, 3, 3, 157, 3, 2, 2, 3, 3, 5, 5, 3, 2, 197, 7, 3, 2, 23, 3, 3, 11, 2, 2, 2, 2, 0, 2, 3, 233, 2, 241, 2, 97, 3, 5, 3, 2, 23, 2, 19, 2, 3, 2, 2, 3, 2, 3, 11, 5, 3, 29, 977, 3, 2, 401, 2, 2, 29, 2, 5, 2, 0, 3, 3, 5, 3, 5, 5, 3, 37, 3, 3, 3, 991, 2, 13, 2, 3, 2, 5, 3, 3, 2, 0, 3, 13, 3, 2, 71, 3, 2, 0, 11, 3, 3, 2]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem rows6 {v : ℕ} (hv : v ∈ segment6.flatMap Prod.snd) (hp : (v-1).Prime) : v-1 ∈ universe139 :=
  OMA.Supplier139Shared.primeRows_sound universe139 (segment6.flatMap Prod.snd) factors6
    (by decide +kernel) (by decide +kernel) hv hp

end OMA.ThirdSupplier139

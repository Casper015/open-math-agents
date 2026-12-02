import SupplierChunks.Large.Values17
import SupplierChunks.Large.Universe
import SupplierChunks.Shared.PrimeRows

namespace OMA.ThirdSupplier139

def factors17 : List ℕ := [2, 5, 7, 2, 0, 3, 2, 2, 2, 2, 3, 3, 2, 11, 2, 5, 2, 0, 3, 2, 5, 3, 3, 3, 7, 2, 5, 3, 2, 5, 3, 1447, 2, 2, 0, 5, 3, 5, 7, 3, 2, 3, 2, 0, 41, 3, 3, 13, 2, 3, 3, 3, 7, 2, 7, 3, 2, 401, 2, 1373, 5, 3, 2, 3, 5, 2, 5, 3, 2, 2, 3, 7, 2, 3, 3, 151, 2, 2, 2087, 2, 1297, 2, 2, 3, 2, 3, 29, 2, 3, 2, 2, 929, 41, 73, 3]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem rows17 {v : ℕ} (hv : v ∈ segment17.flatMap Prod.snd) (hp : (v-1).Prime) : v-1 ∈ universe139 :=
  OMA.Supplier139Shared.primeRows_sound universe139 (segment17.flatMap Prod.snd) factors17
    (by decide +kernel) (by decide +kernel) hv hp

end OMA.ThirdSupplier139

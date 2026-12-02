import SupplierChunks.Large.Values14
import SupplierChunks.Large.Universe
import SupplierChunks.Shared.PrimeRows

namespace OMA.ThirdSupplier139

def factors14 : List ℕ := [47, 2, 0, 3, 2, 23, 53, 3, 2, 3, 3, 937, 7, 2, 3, 2, 0, 3, 2, 2, 2, 2, 0, 2, 7, 17, 3, 73, 2, 5, 3, 3, 3, 2, 2, 3, 2, 0, 2, 5, 5, 2, 5, 3, 3, 2, 5, 3, 7, 2, 5, 59, 3, 2, 29, 3, 2, 0, 3, 83, 5, 3, 5, 101, 3, 2801, 5, 3, 2, 13, 3, 3, 3, 29, 2, 3, 137, 3, 3, 2, 3, 5, 3, 617, 3, 5, 7, 3, 3, 19, 3, 17, 3, 5, 17, 3, 2, 41, 61, 3, 7, 31, 5, 3, 179, 3, 29, 3, 19, 541, 3, 7, 2, 2, 2, 0, 2, 3, 2, 2, 3, 7, 3, 13, 2, 3, 3, 3, 3, 3, 2, 0, 2, 11, 17, 2, 23, 73, 3, 3, 2, 3, 3, 97, 2, 3, 3, 601, 2, 263, 3, 3, 5, 2, 2, 5, 3, 5, 3, 2, 17, 7, 3, 3, 2, 2, 0, 3, 3, 2, 0, 5, 3, 11, 5, 2, 0, 3, 2, 0, 3, 5, 3, 2, 89, 3, 5, 2, 5, 3, 2, 3]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem rows14 {v : ℕ} (hv : v ∈ segment14.flatMap Prod.snd) (hp : (v-1).Prime) : v-1 ∈ universe139 :=
  OMA.Supplier139Shared.primeRows_sound universe139 (segment14.flatMap Prod.snd) factors14
    (by decide +kernel) (by decide +kernel) hv hp

end OMA.ThirdSupplier139

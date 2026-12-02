import SupplierChunks.Large.Values11
import SupplierChunks.Large.Universe
import SupplierChunks.Shared.PrimeRows

namespace OMA.ThirdSupplier139

def factors11 : List ℕ := [2, 3, 2, 0, 5, 37, 3, 2, 5, 3, 5, 5, 3, 5, 5, 3, 997, 3, 2, 3, 3, 2, 2, 7, 3, 3, 19, 5, 5, 3, 79, 3, 2, 3, 67, 3, 127, 3, 3, 31, 3, 3, 7, 3, 3, 2, 0, 2, 2, 0, 2111, 3, 3, 2, 17, 3, 3, 2, 2, 5, 2, 23, 2, 487, 3, 2, 3, 3, 2, 11, 2, 3, 3, 5, 2, 23, 7, 2, 7, 3, 23, 3, 5, 5, 3, 2, 2, 5, 3, 2, 0, 2, 5, 11, 3, 3, 5, 3, 2, 0, 5, 3, 2, 7, 269, 2, 0, 3, 2, 3, 3, 13, 3, 2, 0, 2, 2, 2, 7, 23, 2, 997, 2, 2, 13, 2, 0, 3, 2, 3, 5, 3, 7, 23, 1471, 3, 3, 467, 11, 3, 3, 17, 3, 3, 3, 2, 0, 2, 0, 2, 3, 5, 3, 3, 5, 2, 1249, 5, 3, 2, 3, 7, 2, 3, 2, 2, 11, 5, 3, 2, 11, 113, 2, 2, 0, 31, 3, 2, 3, 17, 3, 3, 3, 3, 13, 2, 0, 2, 2, 1181, 1867, 3]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem rows11 {v : ℕ} (hv : v ∈ segment11.flatMap Prod.snd) (hp : (v-1).Prime) : v-1 ∈ universe139 :=
  OMA.Supplier139Shared.primeRows_sound universe139 (segment11.flatMap Prod.snd) factors11
    (by decide +kernel) (by decide +kernel) hv hp

end OMA.ThirdSupplier139

import SupplierChunks.Large.Values07
import SupplierChunks.Large.Universe
import SupplierChunks.Shared.PrimeRows

namespace OMA.ThirdSupplier139

def factors7 : List ℕ := [2, 5, 3, 2, 0, 233, 3, 13, 2, 0, 3, 3, 5, 3, 7, 2, 3, 2, 13, 2, 0, 5, 3, 5, 3, 3, 2, 3, 2, 0, 3, 7, 2, 11, 3, 31, 3, 7, 2, 0, 2, 0, 3, 2, 2, 41, 2, 5, 2, 5, 2, 2, 0, 3, 3, 5, 2, 0, 3, 7, 2, 0, 5, 3, 2, 29, 3, 5, 3, 3, 7, 3, 2, 0, 3, 5, 29, 3, 3, 7, 3, 3, 2, 0, 3, 3, 5, 2, 2, 19, 7, 3, 2, 0, 3, 2, 3, 11, 2, 2, 5, 2, 3, 5, 3, 3, 11, 2, 2, 0, 3, 2, 2, 2, 7, 229, 2, 11, 3, 2, 3, 5, 571, 5, 3, 3, 11, 3, 1019, 2, 3, 7, 3, 5, 3, 3, 43, 2, 0, 3, 2, 3, 709, 3, 5, 3, 643, 2, 2, 0, 3, 7, 2, 0, 3, 3, 29, 3, 2, 1021, 2, 67, 3, 23, 2, 163, 2, 2, 3, 19, 5, 37, 5, 3, 3, 2, 3, 5, 2, 29, 3, 2, 0, 251, 7, 3, 2, 3, 2, 5, 2, 2]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem rows7 {v : ℕ} (hv : v ∈ segment7.flatMap Prod.snd) (hp : (v-1).Prime) : v-1 ∈ universe139 :=
  OMA.Supplier139Shared.primeRows_sound universe139 (segment7.flatMap Prod.snd) factors7
    (by decide +kernel) (by decide +kernel) hv hp

end OMA.ThirdSupplier139

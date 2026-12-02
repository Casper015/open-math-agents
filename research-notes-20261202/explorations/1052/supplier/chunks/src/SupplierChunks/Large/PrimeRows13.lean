import SupplierChunks.Large.Values13
import SupplierChunks.Large.Universe
import SupplierChunks.Shared.PrimeRows

namespace OMA.ThirdSupplier139

def factors13 : List ℕ := [2, 241, 3, 29, 3, 3, 3, 7, 13, 3, 7, 467, 3, 3, 5, 3, 5, 3, 103, 5, 3, 3, 3, 3, 7, 3, 3, 5, 2, 2, 11, 7, 3, 137, 3, 5, 3, 7, 3, 7, 3, 47, 5, 3, 2, 3, 3, 3, 5, 2, 2, 3, 2, 0, 2, 0, 2, 17, 3, 7, 11, 3, 2, 0, 2, 0, 3, 2, 3, 3, 3, 7, 3, 13, 2, 3, 3, 5, 2, 5, 3, 5, 3, 3, 313, 2, 3, 41, 3, 13, 2, 3, 5, 5, 3, 2, 3, 7, 3, 2, 43, 7, 3, 2, 13, 2, 3, 17, 3, 7, 5, 3, 3, 2, 0, 2, 3, 2, 0, 89, 7, 3, 11, 43, 3, 2, 0, 179, 3, 2, 2, 157, 2, 2, 643, 3, 2, 907, 5, 3, 2, 0, 13, 2, 101, 3, 3, 5, 3, 3, 5, 3, 2, 1973, 5, 3, 2, 2, 3, 5, 113, 3, 2, 3, 3, 5, 3, 3, 11, 5, 3, 3, 2, 5, 5, 2, 17, 3, 3, 5, 881, 3, 1553, 3, 3, 241, 89, 2, 3, 5, 2, 557]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem rows13 {v : ℕ} (hv : v ∈ segment13.flatMap Prod.snd) (hp : (v-1).Prime) : v-1 ∈ universe139 :=
  OMA.Supplier139Shared.primeRows_sound universe139 (segment13.flatMap Prod.snd) factors13
    (by decide +kernel) (by decide +kernel) hv hp

end OMA.ThirdSupplier139

import SupplierChunks.Large.Universe
import SupplierChunks.Large.Bases

namespace OMA.ThirdSupplier139

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem allowedBases : ∀ q ∈ universe139, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 31 → q ≠ 277 → q ≠ 487 → q ∈ multipliers := by decide +kernel

end OMA.ThirdSupplier139

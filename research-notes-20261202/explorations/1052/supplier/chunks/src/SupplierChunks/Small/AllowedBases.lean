import SupplierChunks.Small.Universe
import SupplierChunks.Small.Bases

namespace OMA.Surviving139

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem allowedBases : ∀ q ∈ universe139, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ∈ multipliers := by decide +kernel

end OMA.Surviving139

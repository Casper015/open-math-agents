import SupplierChunks.Small.Bases
import SupplierChunks.Small.Table

namespace OMA.Surviving139

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem close13 : bases13.all closeAt = true := by decide +kernel

end OMA.Surviving139

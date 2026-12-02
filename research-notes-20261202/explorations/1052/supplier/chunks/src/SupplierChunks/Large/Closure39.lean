import SupplierChunks.Large.Bases
import SupplierChunks.Large.Table

namespace OMA.ThirdSupplier139

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem close39 : bases39.all closeAt = true := by decide +kernel

end OMA.ThirdSupplier139

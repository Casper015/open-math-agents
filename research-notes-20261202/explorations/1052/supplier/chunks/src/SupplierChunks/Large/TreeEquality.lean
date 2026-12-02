import SupplierChunks.Large.Table

namespace OMA.ThirdSupplier139
open OMA.Supplier139Shared

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem tableContents : elements valueTree = smoothValues := by decide +kernel

end OMA.ThirdSupplier139

import SupplierChunks.Large.Table

namespace OMA.ThirdSupplier139

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem blockBounds : blocks.all (fun row =>
    row.2.all (fun j => decide (row.1 ≤ j))) = true := by decide +kernel

end OMA.ThirdSupplier139

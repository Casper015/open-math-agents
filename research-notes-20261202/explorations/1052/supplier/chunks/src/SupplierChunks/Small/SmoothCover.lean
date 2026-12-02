import SupplierChunks.Small.ClosureSound
import SupplierChunks.Shared.Cover
import SupplierChunks.Small.Closure00
import SupplierChunks.Small.Closure01
import SupplierChunks.Small.Closure02
import SupplierChunks.Small.Closure03
import SupplierChunks.Small.Closure04
import SupplierChunks.Small.Closure05
import SupplierChunks.Small.Closure06
import SupplierChunks.Small.Closure07
import SupplierChunks.Small.Closure08
import SupplierChunks.Small.Closure09
import SupplierChunks.Small.Closure10
import SupplierChunks.Small.Closure11
import SupplierChunks.Small.Closure12
import SupplierChunks.Small.Closure13
import SupplierChunks.Small.Closure14
import SupplierChunks.Small.Closure15

namespace OMA.Surviving139

theorem allClosed : multipliers.all closeAt = true := by
  simp only [multipliers, List.all_append, close0, close1, close2, close3, close4, close5, close6, close7, close8, close9, close10, close11, close12, close13, close14, close15, Bool.and_self]

theorem smoothCover {k : ℕ} (hk : 0 < k) (hl : k < 200001)
    (h : ∀ q, q.Prime → q ∣ k → q ∈ multipliers) : k ∈ smoothValues :=
  OMA.Supplier139Shared.cover multipliers smoothValues 200001 (by decide)
    (List.all_eq_true.mpr (fun p hp => closeAt_sound p (List.all_eq_true.mp allClosed p hp))) k hk hl h

end OMA.Surviving139

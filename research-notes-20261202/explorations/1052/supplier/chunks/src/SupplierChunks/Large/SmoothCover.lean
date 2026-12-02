import SupplierChunks.Large.ClosureSound
import SupplierChunks.Shared.Cover
import SupplierChunks.Large.Closure00
import SupplierChunks.Large.Closure01
import SupplierChunks.Large.Closure02
import SupplierChunks.Large.Closure03
import SupplierChunks.Large.Closure04
import SupplierChunks.Large.Closure05
import SupplierChunks.Large.Closure06
import SupplierChunks.Large.Closure07
import SupplierChunks.Large.Closure08
import SupplierChunks.Large.Closure09
import SupplierChunks.Large.Closure10
import SupplierChunks.Large.Closure11
import SupplierChunks.Large.Closure12
import SupplierChunks.Large.Closure13
import SupplierChunks.Large.Closure14
import SupplierChunks.Large.Closure15
import SupplierChunks.Large.Closure16
import SupplierChunks.Large.Closure17
import SupplierChunks.Large.Closure18
import SupplierChunks.Large.Closure19
import SupplierChunks.Large.Closure20
import SupplierChunks.Large.Closure21
import SupplierChunks.Large.Closure22
import SupplierChunks.Large.Closure23
import SupplierChunks.Large.Closure24
import SupplierChunks.Large.Closure25
import SupplierChunks.Large.Closure26
import SupplierChunks.Large.Closure27
import SupplierChunks.Large.Closure28
import SupplierChunks.Large.Closure29
import SupplierChunks.Large.Closure30
import SupplierChunks.Large.Closure31
import SupplierChunks.Large.Closure32
import SupplierChunks.Large.Closure33
import SupplierChunks.Large.Closure34
import SupplierChunks.Large.Closure35
import SupplierChunks.Large.Closure36
import SupplierChunks.Large.Closure37
import SupplierChunks.Large.Closure38
import SupplierChunks.Large.Closure39
import SupplierChunks.Large.Closure40
import SupplierChunks.Large.Closure41
import SupplierChunks.Large.Closure42

namespace OMA.ThirdSupplier139

theorem allClosed : multipliers.all closeAt = true := by
  simp only [multipliers, List.all_append, close0, close1, close2, close3, close4, close5, close6, close7, close8, close9, close10, close11, close12, close13, close14, close15, close16, close17, close18, close19, close20, close21, close22, close23, close24, close25, close26, close27, close28, close29, close30, close31, close32, close33, close34, close35, close36, close37, close38, close39, close40, close41, close42, Bool.and_self]

theorem smoothCover {k : ℕ} (hk : 0 < k) (hl : k < 15000001)
    (h : ∀ q, q.Prime → q ∣ k → q ∈ multipliers) : k ∈ smoothValues :=
  OMA.Supplier139Shared.cover multipliers smoothValues 15000001 (by decide)
    (List.all_eq_true.mpr (fun p hp => closeAt_sound p (List.all_eq_true.mp allClosed p hp))) k hk hl h

end OMA.ThirdSupplier139

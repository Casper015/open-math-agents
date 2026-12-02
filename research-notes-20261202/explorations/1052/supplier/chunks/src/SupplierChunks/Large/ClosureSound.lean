import SupplierChunks.Large.TreeEquality
import SupplierChunks.Large.BlockBounds

namespace OMA.ThirdSupplier139
open OMA.Supplier139Shared

theorem closeAt_sound (p : ℕ) (h : closeAt p = true) :
    smoothValues.all (fun j => decide (15000001 ≤ j*p) || smoothValues.contains (j*p)) = true := by
  apply List.all_eq_true.mpr
  intro j hj
  change j ∈ blocks.flatMap Prod.snd at hj
  obtain ⟨row, hr, hj⟩ := List.mem_flatMap.mp hj
  have checked : (decide (15000001 ≤ row.1*p) || row.2.all (fun j => decide (15000001 ≤ j*p) || lookup valueTree (j*p))) = true :=
    List.all_eq_true.mp h row hr
  rcases Bool.or_eq_true_iff.mp checked with large | inside
  · have low : row.1 ≤ j := of_decide_eq_true (List.all_eq_true.mp
        (List.all_eq_true.mp blockBounds row hr) j hj)
    exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true (Nat.le_trans (of_decide_eq_true large)
      (Nat.mul_le_mul_right p low))))
  · rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp inside j hj) with large | hit
    · exact Bool.or_eq_true_iff.mpr (Or.inl large)
    · have present := lookup_sound valueTree (j*p) hit
      rw [tableContents] at present
      exact Bool.or_eq_true_iff.mpr (Or.inr (List.contains_iff_mem.mpr present))

end OMA.ThirdSupplier139

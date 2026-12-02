import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.Prime.Basic

namespace OMA.ThirdSupplier139

def primeGroup11 : List ℕ := [666433, 1048447, 1057981, 1176943, 1177207]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem primeGroup11Ok {q : ℕ} (h : q ∈ primeGroup11) : q.Prime := by
  simp only [primeGroup11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num

end OMA.ThirdSupplier139

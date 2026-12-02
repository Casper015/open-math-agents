import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.Prime.Basic

namespace OMA.ThirdSupplier139

def primeGroup0 : List ℕ := [61, 67, 127, 139, 271]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem primeGroup0Ok {q : ℕ} (h : q ∈ primeGroup0) : q.Prime := by
  simp only [primeGroup0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num

end OMA.ThirdSupplier139

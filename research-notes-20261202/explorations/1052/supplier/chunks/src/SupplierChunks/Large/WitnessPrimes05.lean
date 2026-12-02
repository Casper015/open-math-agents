import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.Prime.Basic

namespace OMA.ThirdSupplier139

def primeGroup5 : List ℕ := [34303, 34543, 35257, 35911, 36313]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem primeGroup5Ok {q : ℕ} (h : q ∈ primeGroup5) : q.Prime := by
  simp only [primeGroup5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num

end OMA.ThirdSupplier139

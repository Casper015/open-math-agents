import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.Prime.Basic

namespace OMA.ThirdSupplier139

def primeGroup6 : List ℕ := [36787, 64513, 68071, 69247, 71167]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem primeGroup6Ok {q : ℕ} (h : q ∈ primeGroup6) : q.Prime := by
  simp only [primeGroup6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num

end OMA.ThirdSupplier139

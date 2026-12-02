import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.Prime.Basic

namespace OMA.ThirdSupplier139

def primeGroup2 : List ℕ := [2311, 4327, 4447, 4621, 8191]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem primeGroup2Ok {q : ℕ} (h : q ∈ primeGroup2) : q.Prime := by
  simp only [primeGroup2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num

end OMA.ThirdSupplier139

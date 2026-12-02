import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.Prime.Basic

namespace OMA.ThirdSupplier139

def primeGroup1 : List ℕ := [541, 577, 1153, 1951, 2143]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem primeGroup1Ok {q : ℕ} (h : q ∈ primeGroup1) : q.Prime := by
  simp only [primeGroup1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num

end OMA.ThirdSupplier139

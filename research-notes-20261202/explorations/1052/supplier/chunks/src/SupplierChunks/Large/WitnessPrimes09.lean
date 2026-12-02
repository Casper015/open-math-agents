import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.Prime.Basic

namespace OMA.ThirdSupplier139

def primeGroup9 : List ℕ := [265471, 274423, 276343, 293221, 314227]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem primeGroup9Ok {q : ℕ} (h : q ∈ primeGroup9) : q.Prime := by
  simp only [primeGroup9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num

end OMA.ThirdSupplier139

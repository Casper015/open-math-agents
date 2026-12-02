import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Surviving139

def primeGroup2 : List ℕ := [1153, 1951, 2143, 2311, 3967]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem primeGroup2Ok {q : ℕ} (h : q ∈ primeGroup2) : q.Prime := by
  simp only [primeGroup2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num

end OMA.Surviving139

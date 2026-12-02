import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.Prime.Basic

namespace OMA.ThirdSupplier139

def primeGroup7 : List ℕ := [72493, 75337, 80341, 130783, 132667]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem primeGroup7Ok {q : ℕ} (h : q ∈ primeGroup7) : q.Prime := by
  simp only [primeGroup7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num

end OMA.ThirdSupplier139

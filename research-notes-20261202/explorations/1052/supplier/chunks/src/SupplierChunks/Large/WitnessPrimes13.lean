import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.Prime.Basic

namespace OMA.ThirdSupplier139

def primeGroup13 : List ℕ := [4229767, 4734397, 4821631, 4884031, 4993987]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem primeGroup13Ok {q : ℕ} (h : q ∈ primeGroup13) : q.Prime := by
  simp only [primeGroup13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num

end OMA.ThirdSupplier139

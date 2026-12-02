import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.Prime.Basic

namespace OMA.ThirdSupplier139

def primeGroup10 : List ℕ := [498613, 528991, 562663, 591391, 618271]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem primeGroup10Ok {q : ℕ} (h : q ∈ primeGroup10) : q.Prime := by
  simp only [primeGroup10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num

end OMA.ThirdSupplier139

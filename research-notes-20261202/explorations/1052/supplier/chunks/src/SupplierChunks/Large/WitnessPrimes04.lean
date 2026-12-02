import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.Prime.Basic

namespace OMA.ThirdSupplier139

def primeGroup4 : List ℕ := [17791, 18427, 18481, 31231, 32257]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem primeGroup4Ok {q : ℕ} (h : q ∈ primeGroup4) : q.Prime := by
  simp only [primeGroup4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num

end OMA.ThirdSupplier139

import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.Prime.Basic

namespace OMA.ThirdSupplier139

def primeGroup8 : List ℕ := [138493, 141223, 147151, 262111, 264007]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem primeGroup8Ok {q : ℕ} (h : q ∈ primeGroup8) : q.Prime := by
  simp only [primeGroup8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num

end OMA.ThirdSupplier139

import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.Prime.Basic

namespace OMA.ThirdSupplier139

def primeGroup14 : List ℕ := [5027101]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem primeGroup14Ok {q : ℕ} (h : q ∈ primeGroup14) : q.Prime := by
  simp only [primeGroup14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> norm_num

end OMA.ThirdSupplier139

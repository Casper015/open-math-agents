import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.Prime.Basic

namespace OMA.ThirdSupplier139

def primeGroup3 : List ℕ := [8893, 9241, 15493, 15607, 16381]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem primeGroup3Ok {q : ℕ} (h : q ∈ primeGroup3) : q.Prime := by
  simp only [primeGroup3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num

end OMA.ThirdSupplier139

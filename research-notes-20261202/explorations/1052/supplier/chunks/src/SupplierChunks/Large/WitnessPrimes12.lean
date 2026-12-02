import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.Prime.Basic

namespace OMA.ThirdSupplier139

def primeGroup12 : List ℕ := [1209583, 2169511, 2433037, 2513551, 2561491]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem primeGroup12Ok {q : ℕ} (h : q ∈ primeGroup12) : q.Prime := by
  simp only [primeGroup12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num

end OMA.ThirdSupplier139

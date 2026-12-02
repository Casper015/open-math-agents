import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Supplier139Shared

theorem primeRows_sound (U xs factors : List ℕ)
    (keys : (xs.zip factors).map Prod.fst = xs)
    (check : (xs.zip factors).all (fun x => decide (x.1 ≤ 2) ||
        decide (1 < x.2 ∧ x.2 < x.1-1 ∧ x.2 ∣ x.1-1) || U.contains (x.1-1)) = true)
    {v : ℕ} (hv : v ∈ xs) (hp : (v-1).Prime) : v-1 ∈ U := by
  rw [← keys, List.mem_map] at hv
  obtain ⟨⟨w,d⟩, hrow, rfl⟩ := hv
  have h := List.all_eq_true.mp check _ hrow
  simp only [Bool.or_eq_true, List.contains_iff_mem, decide_eq_true_eq] at h
  rcases h with (low | ⟨hd,hlt,dvd⟩) | yes
  · have := hp.two_le; omega
  · rcases (Nat.dvd_prime hp).mp dvd with he | he <;> omega
  · exact yes

end OMA.Supplier139Shared

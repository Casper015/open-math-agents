import Mathlib.Data.Nat.Notation

namespace OMA.Supplier139Shared

inductive LookupTree where
  | leaf (xs : List ℕ)
  | fork (pivot : ℕ) (left right : LookupTree)

def elements : LookupTree → List ℕ
  | .leaf xs => xs
  | .fork _ left right => elements left ++ elements right

def lookup : LookupTree → ℕ → Bool
  | .leaf xs, k => xs.contains k
  | .fork pivot left right, k =>
      if k < pivot then lookup left k else lookup right k

theorem lookup_sound (t : LookupTree) (k : ℕ)
    (hit : lookup t k = true) : k ∈ elements t := by
  induction t with
  | leaf xs => exact List.contains_iff_mem.mp hit
  | fork pivot left right ihL ihR =>
    change k ∈ elements left ++ elements right
    by_cases lt : k < pivot
    · exact List.mem_append_left _ (ihL (by simpa only [lookup, if_pos lt] using hit))
    · exact List.mem_append_right _ (ihR (by simpa only [lookup, if_neg lt] using hit))

end OMA.Supplier139Shared

import SupplierChunks.Shared.Types
import SupplierChunks.Large.Universe
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace OMA.ThirdSupplier139
open OMA.Supplier139Shared
open Finset

def witnessPrimes : List ℕ := [61, 67, 127, 139, 271, 541, 577, 1153, 1951, 2143, 2311, 4327, 4447, 4621, 8191, 8893, 9241, 15493, 15607, 16381, 17791, 18427, 18481, 31231, 32257, 34303, 34543, 35257, 35911, 36313, 36787, 64513, 68071, 69247, 71167, 72493, 75337, 80341, 130783, 132667, 138493, 141223, 147151, 262111, 264007, 265471, 274423, 276343, 293221, 314227, 498613, 528991, 562663, 591391, 618271, 666433, 1048447, 1057981, 1176943, 1177207, 1209583, 2169511, 2433037, 2513551, 2561491, 4229767, 4734397, 4821631, 4884031, 4993987, 5027101]

def checkRow (c : Cut) (row : ℕ × (ℕ × ℕ)) : Bool :=
  let p := row.1
  let q := row.2.1
  let r := row.2.2
  decide (p ∈ c.keep ∨ p ∈ c.absent ∨ (q ∈ witnessPrimes ∧ q ≠ 2 ∧ q ≠ 17 ∧ q ∣ p+1 ∧
    ((q < p ∧ q ∉ c.keep) ∨ q*q ∣ p+1 ∨ (r ∈ c.present ∧ r ≠ p ∧ q ∣ r+1))))

def cross (V : List ℕ) : Prop :=
  565296867009460691701625606927542021468098609649 * (∏ p ∈ V.toFinset, (p+1)) * 15000001^V.length <
    2 * (565286815295245532507009974075706863767238213632 * (∏ p ∈ V.toFinset,p) * 14999999^V.length)

instance crossDecidable (V : List ℕ) : Decidable (cross V) := by unfold cross; infer_instance

def certified (c : Cut) : Bool :=
  decide ((universe139.zip c.witnesses).map Prod.fst = universe139) &&
    (universe139.zip c.witnesses).all (checkRow c) && decide (∀ p ∈ c.keep, 0 < p) && decide (cross c.keep)

end OMA.ThirdSupplier139

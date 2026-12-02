import SupplierChunks.Shared.Types
import SupplierChunks.Small.Universe
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace OMA.Surviving139
open OMA.Supplier139Shared
open Finset

def witnessPrimes : List ℕ := [31, 61, 67, 127, 139, 277, 487, 541, 577, 991, 1153, 1951, 2143, 2311, 3967, 4153, 4447, 4621, 7687, 7873, 7933, 8431, 8893, 9241, 17791, 32257, 35911, 65257, 69247, 80341]

def checkRow (c : Cut) (row : ℕ × (ℕ × ℕ)) : Bool :=
  let p := row.1
  let q := row.2.1
  let r := row.2.2
  decide (p ∈ c.keep ∨ p ∈ c.absent ∨ (q ∈ witnessPrimes ∧ q ≠ 2 ∧ q ≠ 17 ∧ q ∣ p+1 ∧
    ((q < p ∧ q ∉ c.keep) ∨ q*q ∣ p+1 ∨ (r ∈ c.present ∧ r ≠ p ∧ q ∣ r+1))))

def cross (V : List ℕ) : Prop :=
  79407170178703792847369427984690869883 * (∏ p ∈ V.toFinset, (p+1)) * 200001^V.length <
    2 * (79397923861173039829423692967831404544 * (∏ p ∈ V.toFinset,p) * 199999^V.length)

instance crossDecidable (V : List ℕ) : Decidable (cross V) := by unfold cross; infer_instance

def certified (c : Cut) : Bool :=
  decide ((universe139.zip c.witnesses).map Prod.fst = universe139) &&
    (universe139.zip c.witnesses).all (checkRow c) && decide (∀ p ∈ c.keep, 0 < p) && decide (cross c.keep)

end OMA.Surviving139

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Cast.Order

namespace OMA.Supplier139FinalNumbers
open Finset

def forced : Finset ℕ := {3,5,7,31,61,67,127,139,271}
def threeMore := insert 487 (insert 541 (insert 577 forced))
def fourMore := insert 277 threeMore
theorem basePower : 2 * 2^26 ∣ ∏ p ∈ forced, (p+1) := by decide +kernel
theorem extraPower : 2 * 2^31 ∣ ∏ p ∈ threeMore, (p+1) := by decide +kernel
theorem aboveTwo : 2 < ∏ p ∈ fourMore, (1+1/(p:ℚ)) := by decide +kernel

end OMA.Supplier139FinalNumbers

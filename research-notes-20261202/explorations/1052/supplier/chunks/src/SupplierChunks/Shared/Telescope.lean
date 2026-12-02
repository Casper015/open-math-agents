import Mathlib

namespace OMA.Supplier139Shared
open Finset

theorem telescope (t : ℚ) (ht : 5 < t) (F : ℕ → ℚ) (h0 : ∀ j, 0 ≤ F j)
    (hF : ∀ j, F j ≤ (t*17^j)/(t*17^j-4)) (k : ℕ) :
    ∏ j ∈ Finset.range k, F j ≤ t/(t-5) := by
  have hgt (j : ℕ) : 5 < t*17^j := by
    have hpow : (1:ℚ) ≤ 17^j := one_le_pow₀ (by norm_num)
    calc 5 < t := ht
         _ ≤ t*17^j := le_mul_of_one_le_right (by linarith) hpow
  have bound (n : ℕ) : (∏ j ∈ Finset.range n, F j) * (t*17^n/(t*17^n-5)) ≤ t/(t-5) := by
    induction n with
    | zero => simp
    | succ n ih =>
      let x := t*(17:ℚ)^n
      have hx : 5 < x := hgt n
      have h17 : t*17^(n+1) = 17*x := by dsimp [x]; ring
      have hstep : x/(x-4) * ((17*x)/(17*x-5)) ≤ x/(x-5) := by
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
        nlinarith
      rw [Finset.prod_range_succ, h17, mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun j _ => h0 j)) ih
      exact (mul_le_mul_of_nonneg_right (hF n) (div_nonneg (by linarith) (by linarith))).trans hstep
  have hone : 1 ≤ t*17^k/(t*17^k-5) := by
    rw [le_div_iff₀ (by linarith [hgt k])]
    linarith
  exact (le_mul_of_one_le_right (Finset.prod_nonneg fun j _ => h0 j) hone).trans (bound k)

end OMA.Supplier139Shared

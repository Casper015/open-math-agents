import SupplierChunks.Large.WitnessPrimes
import SupplierChunks.Large.Inequality
import SupplierChunks.Shared.UpperTail
import SupplierChunks.Shared.Balance

namespace OMA.ThirdSupplier139
open OMA.Supplier139Shared
open Finset

theorem impossible {P : Finset ℕ} (R : Rules P) (a e : ℕ)
    (ha : 20 ≤ a) (he : 4 ≤ e)
    (E : (2^a+1)*(1+17^e)*∏ p ∈ P, (p+1) = 2^(a+1)*17^e*∏ p ∈ P,p)
    (base : ∀ p ∈ P, p < 15000000 → p ∈ universe139) (c : Cut) (ok : certified c = true)
    (inc : ∀ p ∈ c.present, p ∈ P) (exc : ∀ p ∈ c.absent, p ∉ P) : False := by
  simp only [certified, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨keys,check⟩,positive⟩,hc⟩ := ok
  have numeric := cross_sound positive hc
  have below : ∀ p ∈ P, p < 15000000 → p ∈ c.keep := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp hlt
      have mem := base p hp hlt
      rw [← keys, List.mem_map] at mem
      obtain ⟨⟨p, q, r⟩, hrow, rfl⟩ := mem
      have chk := List.all_eq_true.mp check _ hrow
      simp only [checkRow, decide_eq_true_eq] at chk
      rcases chk with keep | ban | ⟨hq,h2,h17,hd,why⟩
      · exact keep
      · exact (exc p ban hp).elim
      · have primeQ := witnessPrime hq
        rcases why with ⟨lt,noq⟩ | square | ⟨rr,ne,dr⟩
        · exact (noq (ih q lt (R.closed q primeQ h2 h17 p hp hd) (by omega))).elim
        · exact (R.square q primeQ h2 h17 p hp square).elim
        · exact (ne (R.unique q primeQ h2 h17 r (inc r rr) p hp dr hd)).elim
  let W := fun p : ℕ => 1+1/(p:ℚ)
  have pos (p : ℕ) : 0 ≤ W p := by dsimp [W]; positivity
  have small : ∏ p ∈ P.filter (fun p => p ∈ c.keep), W p ≤ ∏ p ∈ c.keep.toFinset, W p :=
    Finset.prod_le_prod_of_subset_of_one_le
      (fun _ h => List.mem_toFinset.mpr (Finset.mem_filter.mp h).2)
      (fun p _ => pos p)
      (fun p _ _ => le_add_of_nonneg_right (show (0 : ℚ) ≤ 1/(p:ℚ) by positivity))
  have tail := upper_tail (P:=P) (X:=c.keep) (N:=15000000) (J:=5) (by decide) (by decide)
    R.prime R.closed R.unique below
  have seed : (1+1/(2:ℚ)^a)*(1+1/(17:ℚ)^e) ≤ (1+1/(2:ℚ)^20)*(1+1/(17:ℚ)^4) := by
    have u : 1/(2:ℚ)^a ≤ 1/2^20 := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) ha)
    have v : 1/(17:ℚ)^e ≤ 1/17^4 := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) he)
    exact mul_le_mul (add_le_add_right u 1) (add_le_add_right v 1) (by positivity) (by norm_num)
  have bal := balance_q R.prime E
  change (1+1/(2:ℚ)^a)*(1+1/(17:ℚ)^e)*(∏ p ∈ P,W p) = 2 at bal
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ c.keep) W] at bal
  have bound := mul_le_mul seed (mul_le_mul small tail
    (Finset.prod_nonneg fun p _ => pos p) (Finset.prod_nonneg fun p _ => pos p))
    (mul_nonneg (Finset.prod_nonneg fun p _ => pos p) (Finset.prod_nonneg fun p _ => pos p))
    (by norm_num)
  rw [bal] at bound
  exact (not_lt_of_ge bound) numeric

end OMA.ThirdSupplier139

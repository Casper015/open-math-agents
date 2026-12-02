import Mathlib

/-! Residue capacity for the odd ledger. At level M remove all prime
powers with base 1 modulo M; the discarded factors preserve the residue. -/
namespace Unitary1052.ResidueCut
open Finset

def part (S : Finset ℕ) (x : ℕ) : ℕ := ∏ q ∈ S, q ^ x.factorization q

lemma part_mul (S : Finset ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    part S (a*b) = part S a * part S b := by
  simp only [part, Nat.factorization_mul ha hb, Finsupp.add_apply, pow_add,
    Finset.prod_mul_distrib]

private lemma part_prod {ι : Type*} (S : Finset ℕ) (I : Finset ι)
    (f : ι → ℕ) (pos : ∀ i ∈ I, f i ≠ 0) :
    part S (∏ i ∈ I, f i) = ∏ i ∈ I, part S (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [part]
  | @insert i I fresh ih =>
    rw [Finset.prod_insert fresh, Finset.prod_insert fresh]
    have rest : ∀ j ∈ I, f j ≠ 0 := fun j hj => pos j (mem_insert_of_mem hj)
    rw [part_mul S (pos i (mem_insert_self _ _)) (Finset.prod_ne_zero_iff.mpr rest), ih rest]

private lemma part_eq_of_subset (S : Finset ℕ) {x : ℕ} (hx : x ≠ 0)
    (sub : x.primeFactors ⊆ S) : part S x = x := by
  calc
    part S x = ∏ q ∈ x.primeFactors, q ^ x.factorization q := by
      symm
      apply Finset.prod_subset sub
      intro q _ hn
      have hq : x.factorization q = 0 := by
        by_contra h
        exact hn (show q ∈ x.factorization.support from Finsupp.mem_support_iff.mpr h)
      simp [hq]
    _ = x := (Nat.prod_primeFactors_pow_factorization hx).symm

private lemma neutral_prod (S : Finset ℕ) {M x : ℕ}
    (neutral : ∀ q ∈ S, q ≡ 1 [MOD M]) : part S x ≡ 1 [MOD M] := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [part]
  | @insert q S fresh ih =>
    have a := (neutral q (mem_insert_self _ _)).pow (x.factorization q)
    have b := ih fun r hr => neutral r (mem_insert_of_mem hr)
    simpa only [part,Finset.prod_insert fresh,one_pow,one_mul] using a.mul b

/-- A supplier x supported on P is congruent to the part it sends to
prime bases other than 1 modulo M. -/
lemma residue_le_part (P : Finset ℕ) (M x : ℕ) (hx : x ≠ 0)
    (sub : x.primeFactors ⊆ P) :
    x % M ≤ part (P.filter fun p => ¬ p ≡ 1 [MOD M]) x := by
  classical
  let L := P.filter (fun p => ¬ p ≡ 1 [MOD M])
  have sl : L ⊆ P := filter_subset _ _
  have prod : part (P \ L) x * part L x = x := by
    exact (show part (P \ L) x * part L x = part P x from Finset.prod_sdiff sl).trans
      (part_eq_of_subset P hx sub)
  have h := neutral_prod (P \ L) (M := M) (x := x) (by
    intro q hq
    by_contra hn
    exact (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨(mem_sdiff.mp hq).1,hn⟩))
  have eq : x ≡ part L x [MOD M] := by
    simpa only [prod,one_mul] using h.mul_right (part L x)
  exact (show x % M = part L x % M from eq).trans_le (Nat.mod_le _ _)

/-- For an exact odd ledger m = F∏u, all per-row least residues are
simultaneously payable in the low stratum after the seed is charged. -/
theorem projected_ledger {ι : Type*} (I : Finset ι) (F m M : ℕ) (u : ι → ℕ)
    (hf : F ≠ 0) (pos : ∀ i ∈ I, u i ≠ 0) (balance : m = F * ∏ i ∈ I, u i) :
    let L := m.primeFactors.filter (fun p => ¬ p ≡ 1 [MOD M])
    part L F * (∏ i ∈ I, u i % M) ≤ part L m := by
  classical
  let L := m.primeFactors.filter (fun p => ¬ p ≡ 1 [MOD M])
  change part L F * _ ≤ part L m
  have nz := Finset.prod_ne_zero_iff.mpr pos
  have mn : m ≠ 0 := balance ▸ mul_ne_zero hf nz
  have sub (i) (hi : i ∈ I) : (u i).primeFactors ⊆ m.primeFactors := by
    intro q hq
    obtain ⟨hqP,hd,_⟩ := Nat.mem_primeFactors.mp hq
    apply Nat.mem_primeFactors.mpr
    refine ⟨hqP,?_,mn⟩
    rw [balance]
    exact (hd.trans (Finset.dvd_prod_of_mem u hi)).trans (dvd_mul_left _ _)
  have rhs : part L m = part L F * ∏ i ∈ I, part L (u i) := by
    calc
      _ = part L (F*∏ i ∈ I, u i) := congrArg (part L) balance
      _ = _ := by rw [part_mul L hf nz,part_prod L I u pos]
  rw [rhs]
  exact Nat.mul_le_mul_left _ (Finset.prod_le_prod' fun i hi =>
    residue_le_part m.primeFactors M (u i) (pos i hi) (sub i hi))

end Unitary1052.ResidueCut

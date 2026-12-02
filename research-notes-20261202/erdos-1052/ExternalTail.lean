import Mathlib
/-! Finite reciprocal-mass bounds for external rows. Requires Mathlib. -/
namespace Erdos1052.ExternalTail

open Finset
open scoped BigOperators

variable (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private def mass (s : Finset ℕ) : K := ∑ n ∈ s, 1 / (n : K)

private lemma mass_nonneg (s : Finset ℕ) : 0 ≤ mass K s :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma mass_mono {s t : Finset ℕ} (h : s ⊆ t) : mass K s ≤ mass K t :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)

/-- Overlapping factorizations can only increase the product-side bound. -/
private lemma mass_cover {s a b : Finset ℕ}
    (cover : ∀ n ∈ s, ∃ i ∈ a, ∃ j ∈ b, i*j=n) :
    mass K s ≤ mass K a * mass K b := by
  classical
  let f : ℕ × ℕ → ℕ := fun z => z.1*z.2
  have hsub : s ⊆ (a ×ˢ b).image f := by
    intro n hn
    obtain ⟨i,hi,j,hj,eq⟩ := cover n hn
    exact Finset.mem_image.mpr ⟨(i,j), Finset.mem_product.mpr ⟨hi,hj⟩, eq⟩
  calc
    mass K s ≤ mass K ((a ×ˢ b).image f) := mass_mono K hsub
    _ ≤ ∑ z ∈ a ×ˢ b, 1 / (f z : K) :=
      Finset.sum_image_le_of_nonneg (f := fun i : ℕ => 1 / (i : K))
        (fun _ _ => by positivity)
    _ = mass K a * mass K b := by
      simp only [Finset.sum_product, mass, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp [f, one_div, mul_comm]

private def smoothTo (R : Finset ℕ) (M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 M).filter fun n => n.primeFactors ⊆ R

private lemma mem_smoothTo {R : Finset ℕ} {M n : ℕ} :
    n ∈ smoothTo R M ↔ (1 ≤ n ∧ n ≤ M) ∧ n.primeFactors ⊆ R := by
  simp only [smoothTo, Finset.mem_filter, Finset.mem_Icc]

private lemma divisor_mem {R : Finset ℕ} {M n j : ℕ}
    (hn : n ∈ smoothTo R M) (hj : j ∣ n) : j ∈ smoothTo R M := by
  obtain ⟨⟨hnpos,hnM⟩, hR⟩ := mem_smoothTo.mp hn
  have hn0 : n ≠ 0 := by omega
  have hj0 : j ≠ 0 := by rintro rfl; simp_all
  exact mem_smoothTo.mpr ⟨⟨by omega, (Nat.le_of_dvd hnpos hj).trans hnM⟩,
    (Nat.primeFactors_mono hj hn0).trans hR⟩

-- Dividing a nonunit by one of its prime factors stays inside the same cutoff.
private lemma nonunit_mass (R : Finset ℕ) (M : ℕ) :
    mass K ((smoothTo R M).erase 1) ≤ mass K R * mass K (smoothTo R M) := by
  apply mass_cover K
  intro n hn
  obtain ⟨hne,hs⟩ := Finset.mem_erase.mp hn
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hne
  have hn0 : n ≠ 0 := by have := (mem_smoothTo.mp hs).1.1; omega
  have hqR := (mem_smoothTo.mp hs).2 (Nat.mem_primeFactors.mpr ⟨hq,hd,hn0⟩)
  obtain ⟨j,hj⟩ := hd
  exact ⟨q,hqR,j,divisor_mem hs (hj ▸ dvd_mul_left j q),hj.symm⟩

private lemma pure_mass {p M : ℕ} (hp : 3 ≤ p) (hM : 1 ≤ M) :
    mass K (smoothTo {p} M) ≤ 3 / 2 := by
  let P := smoothTo {p} M
  have h1 : 1 ∈ P := mem_smoothTo.mpr ⟨⟨le_rfl,hM⟩, by simp⟩
  have split : mass K (P.erase 1) + 1 = mass K P := by
    simpa [mass] using (Finset.sum_erase_add P (fun n : ℕ => 1 / (n : K)) h1)
  have h : mass K (P.erase 1) ≤ (1 / (p : K)) * mass K P := by
    simpa only [mass, Finset.sum_singleton, P] using nonunit_mass K {p} M
  have hpK : (3 : K) ≤ (p : K) := by exact_mod_cast hp
  have small := one_div_le_one_div_of_le (by norm_num : (0:K) < 3) hpK
  have h' := h.trans (mul_le_mul_of_nonneg_right small (mass_nonneg K P))
  linarith

/-- For H = R.erase p, let D be the sum of the reciprocals of H. Bound the sum
over any finite set of distinct rows x = 2^b*d with b = 1 or 2, d positive
and R-smooth, and at least one divisor from H. Specialize K to ℚ or ℝ. -/
theorem external_row_mass_le (R Y : Finset ℕ) (p : ℕ) (hp : 3 ≤ p)
    (hD : (∑ q ∈ R.erase p, 1 / (q : K)) < 1)
    (rows : ∀ x ∈ Y, ∃ b d : ℕ, (b = 1 ∨ b = 2) ∧ x = 2^b*d ∧
      0 < d ∧ d.primeFactors ⊆ R ∧ ∃ q ∈ R.erase p, q ∣ d) :
    let D : K := ∑ q ∈ R.erase p, 1 / (q : K)
    (∑ x ∈ Y, 1 / (x : K)) ≤ (9/8 : K)*D/(1-D) := by
  classical
  let H := R.erase p
  let D := mass K H
  change D < 1 at hD
  change mass K Y ≤ (9/8 : K)*D/(1-D)
  let M := Y.sup id + 1
  let S := smoothTo R M
  let hit := fun d : ℕ => ∃ q ∈ H, q ∣ d
  let E := S.filter hit
  let A := S.filter (fun d => ¬ hit d)
  have hA : A ⊆ smoothTo {p} M := by
    intro n hn
    obtain ⟨hs,hnone⟩ := Finset.mem_filter.mp hn
    obtain ⟨hI,hR⟩ := mem_smoothTo.mp hs
    refine mem_smoothTo.mpr ⟨hI, fun q hq => Finset.mem_singleton.mpr ?_⟩
    by_contra ne
    exact hnone ⟨q, Finset.mem_erase.mpr ⟨ne,hR hq⟩, Nat.dvd_of_mem_primeFactors hq⟩
  have hpure : mass K A ≤ 3/2 := (mass_mono K hA).trans (pure_mass K hp (by dsimp [M]; omega))
  have hsplit : mass K E + mass K A = mass K S :=
    Finset.sum_filter_add_sum_filter_not S hit (fun n : ℕ => 1 / (n : K))
  have hext : mass K E ≤ D * mass K S := by
    apply mass_cover K
    intro n hn
    obtain ⟨hs,q,hq,j,hj⟩ := Finset.mem_filter.mp hn
    exact ⟨q,hq,j,divisor_mem hs (hj ▸ dvd_mul_left j q),hj.symm⟩
  have hD0 : 0 ≤ D := mass_nonneg K H
  have hS : mass K S ≤ mass K E + 3/2 := by linarith only [hpure,hsplit]
  have he := hext.trans (mul_le_mul_of_nonneg_left hS hD0)
  have hbound : mass K E ≤ ((3/2 : K)*D)/(1-D) := by
    apply (le_div_iff₀ (sub_pos.mpr hD)).mpr
    nlinarith only [he]
  have hrows : mass K Y ≤ mass K ({2,4} : Finset ℕ) * mass K E := by
    apply mass_cover K
    intro x hx
    obtain ⟨b,d,hb,heq,hd,hR,hhit⟩ := rows x hx
    have hxM : x ≤ Y.sup id := Finset.le_sup (f := id) hx
    have hdle : d ≤ x := by
      rw [heq]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    have hs : d ∈ S := mem_smoothTo.mpr ⟨⟨hd,by dsimp [M]; omega⟩,hR⟩
    refine ⟨2^b, ?_, d, Finset.mem_filter.mpr ⟨hs,hhit⟩, heq.symm⟩
    rcases hb with rfl | rfl <;> decide
  have h24 : mass K ({2,4} : Finset ℕ) = 3/4 := by norm_num [mass, Finset.sum_insert]
  rw [h24] at hrows
  calc
    mass K Y ≤ (3/4 : K) * mass K E := hrows
    _ ≤ (3/4 : K) * (((3/2 : K)*D)/(1-D)) :=
      mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ = (9/8 : K)*D/(1-D) := by ring

end Erdos1052.ExternalTail

#print axioms Erdos1052.ExternalTail.external_row_mass_le

import OMAReductions.R_Erdos1052_erdos_1052_R14
import Mathlib

/-! # The finite part of the two-residual-base classification -/

namespace RankTwoFinite

open Finset
open OMA.R_Erdos1052_erdos_1052_R14

private def seed (a : ℕ) := 2^a + 1
private def fixedPower (a p : ℕ) := p ^ (seed a).factorization p
private def base (a : ℕ) (C : Finset ℕ) := 2^a * ∏ p ∈ C, fixedPower a p
private def coeff (a : ℕ) (C : Finset ℕ) := seed a * ∏ p ∈ C, (1 + fixedPower a p)

-- A deliberate relaxation: the unknown components can be arbitrary positive
-- integers, even equal or noncoprime. The full product identity is checked last.
private def candidates : Finset ℕ :=
  {6, 60, 72, 84, 90, 120, 840, 900, 1080, 1200, 2160, 2448, 3168, 44352,
   47520, 63360, 87360, 524160, 544896}

private abbrev winner (n : ℕ) := n = 6 ∨ n = 60 ∨ n = 90 ∨ n = 87360

private abbrev rowOK (g A B : ℕ) : Prop :=
  (A = B → g ∈ candidates) ∧
  (A < B →
    64*A < 49*B ∧
    (let x := A / (B-A)
     A*(x+1) = B*x → g*x ∈ candidates) ∧
    (∀ x ∈ Icc 1 6, A*(x+1) < B*x →
      let y := A*(x+1) / (B*x-A*(x+1))
      x ≤ y → A*(x+1)*(y+1) = B*x*y → g*x*y ∈ candidates))

-- 34 rows, irrespective of the sizes of the two unknown components.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem table : ∀ a ∈ Icc 1 11, ∀ C ∈ (seed a).primeFactors.powerset,
    rowOK (base a C) (coeff a C) (2 * base a C) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem final_sieve : ∀ n ∈ candidates,
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2*n → winner n := by
  decide +kernel

private theorem two_ordered {g A B x y : ℕ} (hr : rowOK g A B) (hA : 0 < A)
    (hx : 0 < x) (hxy : x ≤ y) (hb : A*(x+1)*(y+1) = B*x*y) :
    g*x*y ∈ candidates := by
  have hpos : 0 < A*(x+1) := Nat.mul_pos hA (Nat.succ_pos _)
  have hden : A*(x+1) < B*x := by
    by_contra! h
    have hm := Nat.mul_le_mul_right y h
    nlinarith only [hb, hm, hpos]
  have hAB : A < B := by
    by_contra! h
    have hm := Nat.mul_le_mul_right x h
    nlinarith only [hden, hm, hA]
  obtain ⟨hcut, _, ht⟩ := hr.2 hAB
  have hsmall : x ≤ 6 := by
    by_contra! h
    have h1 : 7*(x+1) ≤ 8*x := by omega
    have h2 : 7*(y+1) ≤ 8*y := by omega
    have hup := Nat.mul_le_mul_left A (Nat.mul_le_mul h1 h2)
    have hlow := Nat.mul_lt_mul_of_pos_right hcut (Nat.mul_pos hx (hx.trans_le hxy))
    nlinarith only [hup, hlow, hb]
  have hsub : (B*x - A*(x+1))*y = A*(x+1) := by
    have he : B*x*y = A*(x+1)*y + A*(x+1) := by nlinarith only [hb]
    rw [Nat.sub_mul, he]
    omega
  have hy := Nat.eq_div_of_mul_eq_right (Nat.sub_ne_zero_of_lt hden) hsub
  have entry := ht x (mem_Icc.mpr ⟨hx, hsmall⟩) hden
  change x ≤ A*(x+1)/(B*x-A*(x+1)) → _ at entry
  rw [← hy] at entry
  exact entry hxy hb

private theorem complete_row {g A B : ℕ} (hr : rowOK g A B) (hA : 0 < A)
    (R : Finset ℕ) (Q : ℕ → ℕ) (hpos : ∀ p ∈ R, 0 < Q p) (hcard : R.card ≤ 2)
    (hb : A * (∏ p ∈ R, (1+Q p)) = B * ∏ p ∈ R, Q p) :
    g * (∏ p ∈ R, Q p) ∈ candidates := by
  have hc : R.card = 0 ∨ R.card = 1 ∨ R.card = 2 := by omega
  rcases hc with h | h | h
  · obtain rfl := Finset.card_eq_zero.mp h
    simpa using hr.1 (by simpa using hb)
  · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h
    simp only [Finset.prod_singleton] at hb ⊢
    have hAB : A < B := by
      by_contra! hh
      have hm := Nat.mul_le_mul_right (Q p) hh
      nlinarith only [hb, hm, hA]
    have hid : (B-A)*Q p = A := by
      have he : B*Q p = A*Q p + A := by nlinarith only [hb]
      rw [Nat.sub_mul, he]
      omega
    have hx := Nat.eq_div_of_mul_eq_right (Nat.sub_ne_zero_of_lt hAB) hid
    have entry := (hr.2 hAB).2.1
    change A*(A/(B-A)+1) = B*(A/(B-A)) → g*(A/(B-A)) ∈ candidates at entry
    rw [← hx] at entry
    exact entry (by simpa only [Nat.add_comm 1] using hb)
  · obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp h
    rw [Finset.prod_pair hpq, Finset.prod_pair hpq] at hb
    rw [Finset.prod_pair hpq]
    have hp := hpos p (by simp)
    have hq := hpos q (by simp)
    rcases le_total (Q p) (Q q) with hle | hle
    · have hv := two_ordered hr hA hp hle (by simpa [Nat.add_comm, Nat.mul_assoc] using hb)
      simpa only [Nat.mul_assoc] using hv
    · have hv := two_ordered hr hA hq hle (by simpa [Nat.add_comm, Nat.mul_comm,
          Nat.mul_left_comm, Nat.mul_assoc] using hb)
      simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hv

/-- Finite exhaustion after the analytic bound. The support restriction is on
the actual residual quotient, including any prime shared with the seed. -/
theorem classify {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : n.factorization 2 ≤ 11)
    (hrank : ((n / 2^(n.factorization 2)) / (2^(n.factorization 2)+1)).primeFactors.card ≤ 2) :
    n = 6 ∨ n = 60 ∨ n = 90 ∨ n = 87360 := by
  classical
  let a := n.factorization 2
  let F := seed a
  let T := (n / 2^a) / F
  let R := T.primeFactors
  let O := n.primeFactors.erase 2
  let C := O \ R
  let Q := fun p : ℕ => p ^ n.factorization p
  have hn0 := hn.2.ne'
  have h2div := two_dvd_of_isUnitaryPerfect hn
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2div, hn0⟩
  have ha0 : 0 < a := Nat.prime_two.factorization_pos_of_dvd hn0 h2div
  have hF0 : F ≠ 0 := Nat.succ_ne_zero _
  have ht : (∏ p ∈ n.primeFactors.erase 2, ordCompl[2] (1 + p ^ n.factorization p)) = T :=
    quotient_identity hn
  have hFT : F*T = ordCompl[2] n := by rw [← ht]; exact oddpart_balance hn
  have hT0 : T ≠ 0 := by
    intro hz
    have hpos := Nat.ordCompl_pos 2 hn0
    rw [hz, Nat.mul_zero] at hFT
    omega
  have hRsub : R ⊆ O := residual_subset hn ht
  have hCsub : C ⊆ F.primeFactors := by
    intro p hp
    obtain ⟨hpO, hpR⟩ := Finset.mem_sdiff.mp hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors
      (Finset.mem_erase.mp hpO).2, seed_of_external hn ht hpO hpR, hF0⟩
  have hfixed (p : ℕ) (hp : p ∈ C) : fixedPower a p = Q p := by
    obtain ⟨hpO, hpR⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp hpO
    have hpr := Nat.prime_of_mem_primeFactors hpn
    have hnot : ¬ p ∣ T := fun h => hpR (Nat.mem_primeFactors.mpr ⟨hpr, h, hT0⟩)
    have heq := congrArg (fun z : ℕ => z.factorization p) hFT
    change (F*T).factorization p = (ordCompl[2] n).factorization p at heq
    rw [Nat.factorization_mul hF0 hT0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnot, add_zero, Nat.factorization_ordCompl,
      Finsupp.erase_ne hp2] at heq
    exact congrArg (fun e : ℕ => p^e) heq
  have hpart (f : ℕ → ℕ) :
      (∏ p ∈ C, f p) * (∏ p ∈ R, f p) = ∏ p ∈ O, f p := Finset.prod_sdiff hRsub
  have hbase : base a C = 2^a * ∏ p ∈ C, Q p :=
    congrArg (fun z => 2^a*z) (Finset.prod_congr rfl hfixed)
  have hcoeff : coeff a C = F * ∏ p ∈ C, (1+Q p) := by
    apply congrArg (fun z => F*z)
    exact Finset.prod_congr rfl (fun p hp => congrArg (fun x : ℕ => 1+x) (hfixed p hp))
  have hden : base a C * (∏ p ∈ R, Q p) = n := by
    rw [hbase, Nat.mul_assoc, hpart]
    exact (Finset.mul_prod_erase n.primeFactors Q h2).trans (prod_primeFactors_pow_self hn0)
  have hnum : coeff a C * (∏ p ∈ R, (1+Q p)) = 2*n := by
    rw [hcoeff, Nat.mul_assoc, hpart]
    have hbinary : F = 1+Q 2 := Nat.add_comm _ _
    rw [hbinary]
    exact (Finset.mul_prod_erase n.primeFactors (fun p => 1+Q p) h2).trans (prod_eq_two_mul hn)
  have hbal : coeff a C * (∏ p ∈ R, (1+Q p)) = (2 * base a C) * ∏ p ∈ R, Q p := by
    rw [Nat.mul_assoc 2, hden, hnum]
  have htable := table a (mem_Icc.mpr ⟨ha0, ha⟩) C (Finset.mem_powerset.mpr hCsub)
  have hcoefPos : 0 < coeff a C := Nat.mul_pos (Nat.succ_pos _)
    (Finset.prod_pos (fun p _ => by omega))
  have hQpos (p : ℕ) (hp : p ∈ R) : 0 < Q p :=
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (hRsub hp))).pos _
  have hc := complete_row htable hcoefPos R Q hQpos hrank hbal
  rw [hden] at hc
  exact final_sieve n hc (prod_eq_two_mul hn)

end RankTwoFinite

#print axioms RankTwoFinite.classify

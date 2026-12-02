import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib

namespace UnitaryGap

noncomputable section

private def factor (x : ℕ) : ℝ := 1 + 1 / (x : ℝ)

private def mass (L : List ℕ) : ℝ := (L.map factor).prod

private lemma one_le_factor (x : ℕ) : 1 ≤ factor x := by
  unfold factor
  have : 0 ≤ 1 / (x : ℝ) := by positivity
  linarith

private lemma one_le_mass (L : List ℕ) : 1 ≤ mass L := by
  apply List.one_le_prod
  intro y hy
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
  exact one_le_factor x

private theorem gap_to (K : ℕ) : ∀ r : ℝ, ∃ δ : ℝ, 0 < δ ∧
    ∀ L : List ℕ, L.length ≤ K → mass L < r → mass L ≤ r - δ := by
  classical
  induction K with
  | zero =>
    intro r
    by_cases hr : 1 < r
    · refine ⟨r - 1, sub_pos.mpr hr, ?_⟩
      intro L hL _
      have hnil : L = [] := List.length_eq_zero_iff.mp (by omega)
      subst L
      simp [mass] <;> linarith
    · exact ⟨1, zero_lt_one, fun L _ h => (hr ((one_le_mass L).trans_lt h)).elim⟩
  | succ k ih =>
    intro r
    by_cases hr : 1 < r
    · let s : ℝ := (1+r)/2
      have hs : 1 < s := by dsimp [s]; linarith
      have hsr : s < r := by dsimp [s]; linarith
      have hlim : Filter.Tendsto (fun n : ℕ => factor n ^ (k+1))
          Filter.atTop (nhds 1) := by
        have ht := (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa [factor] using ht.pow (k+1)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hs))
      let B := N + 1
      have hB : 0 < B := Nat.succ_pos N
      have hcut : factor B ^ (k+1) < s := hN B (Nat.le_succ N)
      let d (x : ℕ) : ℝ := Classical.choose (ih (r / factor x))
      have hd (x : ℕ) : 0 < d x ∧ ∀ L : List ℕ, L.length ≤ k →
          mass L < r / factor x → mass L ≤ r / factor x - d x :=
        Classical.choose_spec (ih (r / factor x))
      obtain ⟨i, _, hmin⟩ := (Finset.range (B+1)).exists_min_image
        (fun x => factor x * d x) ⟨0, by simp⟩
      have hf (x : ℕ) : 0 < factor x := zero_lt_one.trans_le (one_le_factor x)
      refine ⟨min (r-s) (factor i * d i),
        lt_min (sub_pos.mpr hsr) (mul_pos (hf i) (hd i).1), ?_⟩
      intro L hlen hlt
      by_cases hsmall : ∃ x ∈ L, x < B
      · obtain ⟨x, hx, hxB⟩ := hsmall
        have heq : factor x * mass (L.erase x) = mass L := List.prod_map_erase factor hx
        have herase : (L.erase x).length ≤ k := by
          rw [List.length_erase_of_mem hx]
          omega
        have hlt' : mass (L.erase x) < r / factor x := by
          apply (lt_div_iff₀ (hf x)).mpr
          rw [mul_comm, heq]
          exact hlt
        have hbound := (hd x).2 (L.erase x) herase hlt'
        have hstep : mass L ≤ r - factor x * d x := by
          calc
            mass L = factor x * mass (L.erase x) := heq.symm
            _ ≤ factor x * (r / factor x - d x) :=
              mul_le_mul_of_nonneg_left hbound (hf x).le
            _ = r - factor x * d x := by
              rw [mul_sub, mul_comm (factor x) (r / factor x), div_mul_cancel₀ _ (hf x).ne']
        have hm := hmin x (Finset.mem_range.mpr (show x < B+1 by omega))
        exact hstep.trans (sub_le_sub_left ((min_le_right _ _).trans hm) r)
      · have hfac (x : ℕ) (hx : x ∈ L) : factor x ≤ factor B := by
          have hxB : B ≤ x := le_of_not_gt (fun h => hsmall ⟨x, hx, h⟩)
          have hpos : (0 : ℝ) < B := by exact_mod_cast hB
          have hrec : 1 / (x : ℝ) ≤ 1 / (B : ℝ) :=
            one_div_le_one_div_of_le hpos (by exact_mod_cast hxB)
          unfold factor
          linarith
        have hprod : mass L ≤ factor B ^ L.length := by
          have hc := List.prod_map_le_prod_map₀ (s := L) factor
            (Function.const ℕ (factor B)) (fun x _ => (hf x).le) hfac
          simpa only [mass, List.map_const, List.prod_replicate] using hc
        have hbelow := (hprod.trans (pow_le_pow_right₀ (one_le_factor B) hlen)).trans_lt hcut
        have hδ : min (r-s) (factor i * d i) ≤ r-s := min_le_left _ _
        linarith
    · exact ⟨1, zero_lt_one, fun L _ h => (hr ((one_le_mass L).trans_lt h)).elim⟩

/-- Products of a bounded number of integer Euler factors leave a uniform
one-sided gap below every real target. Repeated atoms are permitted. -/
theorem uniform_gap_below (K : ℕ) (r : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ L : List ℕ, L.length ≤ K → (∀ x ∈ L, 0 < x) →
      (L.map (fun (x : ℕ) => 1 + 1 / (x : ℝ))).prod < r →
      (L.map (fun (x : ℕ) => 1 + 1 / (x : ℝ))).prod ≤ r - δ := by
  obtain ⟨δ, hp, h⟩ := gap_to K r
  exact ⟨δ, hp, fun L hlen _ hlt => h L hlen hlt⟩

theorem uniform_gap (K : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ L : List ℕ, L.length ≤ K → (∀ x ∈ L, 0 < x) →
      (L.map (fun (x : ℕ) => 1 + 1 / (x : ℝ))).prod < 2 →
      (L.map (fun (x : ℕ) => 1 + 1 / (x : ℝ))).prod ≤ 2 - δ :=
  uniform_gap_below K 2

end

end UnitaryGap


/-! A rank bound for the Euler factors of primes in one progression.
The estimates are over the rationals. All parameters are finite. -/
namespace UnitaryProgression
open Finset

/-- A single Euler factor at rank j. Bernoulli is used on its reciprocal. -/
theorem factor_at_rank {p b j : ℕ} (hb : 0 < b) (hj : 0 < j)
    (hsize : 2*b*j ≤ p) :
    (1 + 1/(p:ℚ))^b ≤ ((j:ℚ)+1)/j := by
  have hp : 0 < p := lt_of_lt_of_le (by positivity) hsize
  have ppos : (0:ℚ) < p := by exact_mod_cast hp
  have jpos : (0:ℚ) < j := by exact_mod_cast hj
  let x : ℚ := (p:ℚ)/(p+1)
  have xpos : 0 ≤ x := by dsimp [x]; positivity
  have bern := one_add_mul_sub_le_pow (show -1 ≤ x by linarith) b
  have rank : (2:ℚ)*b*j ≤ p := by exact_mod_cast hsize
  have jb : (b:ℚ) ≤ b*j := by
    have := Nat.le_mul_of_pos_right b hj
    exact_mod_cast this
  have low : (j:ℚ)/(j+1) ≤ 1 + b*(x-1) := by
    dsimp [x]
    field_simp
    nlinarith
  have lower := low.trans bern
  have product_one : (1 + 1/(p:ℚ))^b * x^b = 1 := by
    rw [← mul_pow]
    have : (1+1/(p:ℚ))*x=1 := by dsimp [x]; field_simp
    rw [this,one_pow]
  have mulB := mul_le_mul_of_nonneg_left lower (by positivity : 0 ≤ (1+1/(p:ℚ))^b)
  rw [product_one] at mulB
  rw [le_div_iff₀ jpos]
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (j:ℚ)+1)] at mulB
  linarith

/-- On any increasing list with p(j) at least 2b(j+1), the entire b-th
power of the contribution is bounded by the number of primes plus one. -/
theorem progression_mass (b : ℕ) (hb : 0 < b) (p : ℕ → ℕ) (s : ℕ)
    (hr : ∀ j<s, 2*b*(j+1) ≤ p j) :
    (∏ j ∈ range s, (1+1/(p j:ℚ)))^b ≤ (s:ℚ)+1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    have old := ih (fun j h => hr j (by omega))
    have new := factor_at_rank hb (Nat.succ_pos s) (hr s (by omega))
    rw [prod_range_succ, mul_pow]
    have h := mul_le_mul old new (by positivity) (by positivity)
    refine h.trans_eq ?_
    push_cast
    field_simp

/-- If the low factors and the binary factor give a ratio A and have to be
completed to exactly 2 by the progression, the gap to 2 obeys this bound. -/
theorem residual_gap {b s : ℕ} (hb : 0 < b) (p : ℕ → ℕ)
    (hr : ∀ j<s, 2*b*(j+1) ≤ p j)
    (A : ℚ) (hA : 0 < A)
    (balance : A * (∏ j ∈ range s, (1+1/(p j:ℚ))) = 2) :
    (2/A)^b ≤ (s:ℚ)+1 := by
  have hprod : 2/A = ∏ j ∈ range s, (1+1/(p j:ℚ)) := by
    apply (div_eq_iff hA.ne').mpr
    simpa [mul_comm] using balance.symm
  rw [hprod]
  exact progression_mass b hb p s hr

private lemma rank_cancel (j : ℕ) : (((j:ℚ)+1+1)/((j:ℚ)+1))*((j:ℚ)+1) = (j:ℚ)+1+1 := by
  field_simp

/-- The power bound on an actual set of bases, allowing prime-power
components Q p greater than the base p. No primality hypothesis is needed. -/
theorem progression_finset (b : ℕ) (hb : 0 < b) (S : Finset ℕ) (Q : ℕ → ℕ)
    (hS : ∀ p ∈ S, 1 < p ∧ p ≡ 1 [MOD 2*b] ∧ p ≤ Q p) :
    (∏ p ∈ S, (1+1/(Q p:ℚ)))^b ≤ (S.card:ℚ)+1 := by
  classical
  let m := 2*b
  have hm : 1 < m := by dsimp [m]; omega
  let rank := fun x : ℕ => x / m
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert p s hlt ih =>
    have fresh : p ∉ s := fun h => (lt_irrefl p) (hlt _ h)
    have each x (hx : x ∈ insert p s) : x = 1 + m * rank x := by
      have hmod : x % m = 1 := by
        have h := (hS x hx).2.1
        change x%m=1%m at h
        rwa [Nat.mod_eq_of_lt hm] at h
      simpa only [hmod] using (Nat.mod_add_div x m).symm
    have rankpos x (hx : x ∈ insert p s) : 0 < rank x := by
      by_contra! he
      have z : rank x=0 := by omega
      have h := each x hx
      rw [z,Nat.mul_zero,Nat.add_zero] at h
      have := (hS x hx).1; omega
    have cardbound : s.card ≤ rank p - 1 := by
      rw [← Nat.card_Ico 1 (rank p)]
      apply Finset.card_le_card_of_injOn rank
      · intro x hx
        have hxx := each x (mem_insert_of_mem hx)
        have hpp := each p (mem_insert_self p s)
        apply Finset.mem_Ico.mpr
        refine ⟨rankpos _ (mem_insert_of_mem hx), ?_⟩
        by_contra! hxorder
        have hmul := Nat.mul_le_mul_left m hxorder
        have := hlt _ hx
        omega
      · intro x hx y hy heq
        rw [each x (mem_insert_of_mem hx), each y (mem_insert_of_mem hy), heq]
    have rpos := rankpos p (mem_insert_self _ _)
    have rle : s.card+1 ≤ rank p := by omega
    have pp := each p (mem_insert_self _ _)
    have small : 2*b*(s.card+1) ≤ Q p := by
      have hmle := Nat.mul_le_mul_left m rle
      change m*(s.card+1) ≤ Q p
      have := (hS p (mem_insert_self _ _)).2.2
      omega
    have hnew := factor_at_rank hb (Nat.succ_pos s.card) small
    have hold := ih (fun x hx => hS x (mem_insert_of_mem hx))
    rw [Finset.prod_insert fresh,mul_pow,Finset.card_insert_of_notMem fresh]
    have h := mul_le_mul hnew hold (by positivity) (by positivity)
    refine h.trans_eq ?_
    simpa only [Nat.cast_succ, Nat.cast_add, Nat.cast_one] using rank_cancel s.card

private theorem threshold_growth (a : ℕ) (ha : 4096 ≤ a) :
    2*((a:ℚ)+2) < (385/384:ℚ)^a := by
  induction a,ha using Nat.le_induction with
  | base =>
    have h128 : (4/3:ℚ) ≤ (385/384:ℚ)^128 := by norm_num
    calc
      2*((4096:ℚ)+2) < (4/3:ℚ)^32 := by norm_num
      _ ≤ ((385/384:ℚ)^128)^32 := by gcongr
      _ = _ := by rw [← pow_mul]
  | succ a ha ih =>
    have ha' : (4096:ℚ) ≤ a := by exact_mod_cast ha
    rw [pow_succ]
    push_cast
    calc
      _ ≤ (2*((a:ℚ)+2))*(385/384) := by linarith
      _ < _ := mul_lt_mul_of_pos_right ih (by norm_num)

/-- At large binary exponents, four ordinary odd components of maximal
possible abundance do not suffice if the rest obey the rank bound. -/
theorem large_exponent_contradiction {a s : ℕ} (ha : 4096 ≤ a) (hs : s ≤ a+1)
    (U V : ℚ) (hU : 0 ≤ U) (hV : 0 ≤ V) (small : U ≤ 768/385)
    (mass : V^a ≤ (s:ℚ)+1) (bal : (1+1/(2:ℚ)^a)*U*V=2) : False := by
  have binary (n : ℕ) : 2*n ≤ 2^n := by
    induction n with
    | zero => decide
    | succ n ih =>
      cases n with
      | zero => decide
      | succ k => rw [pow_succ]; omega
  let c : ℚ := 1+1/(2:ℚ)^a
  have hc : 0 < c := by dsimp [c]; positivity
  have binBound : c^a ≤ 2 := by
    have h := factor_at_rank (show 0<a by omega) (by decide : 0 < 1)
      (p := 2^a) (by simpa using binary a)
    norm_num [c] at h ⊢
    exact h
  have low : (385/384:ℚ) ≤ c*V := by
    change c*U*V = 2 at bal
    have temp := mul_le_mul_of_nonneg_right small (mul_nonneg hc.le hV)
    nlinarith only [temp,bal]
  have hpow := pow_le_pow_left₀ (by norm_num : (0:ℚ)≤385/384) low a
  rw [mul_pow] at hpow
  have maxprod := mul_le_mul binBound mass (pow_nonneg hV a) (by norm_num)
  have hsa : (s:ℚ) ≤ a+1 := by exact_mod_cast hs
  linarith [threshold_growth a ha, hpow.trans maxprod]

/-- The largest possible product of at most four odd-prime Euler factors
is attained at the primes 3, 5, 7, and 11. -/
theorem four_odd_upper (S : Finset ℕ) (Q : ℕ → ℕ) (hcard : S.card ≤ 4)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≤ Q p) :
    (∏ p ∈ S, (1 + 1 / (Q p : ℚ))) ≤ 768 / 385 := by
  classical
  let bump (r : ℕ) (u : ℚ) (p : ℕ) := if p = r then u else 1
  have bump_bound (r : ℕ) (u : ℚ) (hu : 1 ≤ u) :
      (∏ p ∈ S, bump r u p) ≤ u := by
    change (∏ p ∈ S, if p = r then u else 1) ≤ u
    rw [Finset.prod_ite_eq' S r (fun _ => u)]
    split_ifs <;> first | exact le_rfl | exact hu
  have point (p : ℕ) (hp : p ∈ S) :
      1 + 1 / (Q p : ℚ) ≤
        (12 / 11 : ℚ) * bump 3 (11/9) p * bump 5 (11/10) p * bump 7 (22/21) p := by
    obtain ⟨hprime, hodd, hQ⟩ := hS p hp
    have hpq : (0 : ℚ) < p := by exact_mod_cast hprime.pos
    have bound : 1 + 1 / (Q p : ℚ) ≤ 1 + 1 / (p : ℚ) :=
      add_le_add_right (one_div_le_one_div_of_le hpq (by exact_mod_cast hQ)) 1
    apply bound.trans
    by_cases p3 : p = 3
    · subst p
      norm_num [bump]
    by_cases p5 : p = 5
    · subst p
      norm_num [bump]
    by_cases p7 : p = 7
    · subst p
      norm_num [bump]
    have eleven : 11 ≤ p := by
      by_contra! h
      interval_cases p <;> norm_num at *
    have inv : 1 / (p : ℚ) ≤ 1 / 11 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast eleven)
    simp only [bump, if_neg p3, if_neg p5, if_neg p7, mul_one]
    linarith
  have b3 := bump_bound 3 (11/9) (by norm_num)
  have b5 := bump_bound 5 (11/10) (by norm_num)
  have b7 := bump_bound 7 (22/21) (by norm_num)
  have base : (12 / 11 : ℚ)^S.card ≤ (12 / 11 : ℚ)^4 :=
    pow_le_pow_right₀ (by norm_num) hcard
  calc
    (∏ p ∈ S, (1 + 1 / (Q p : ℚ))) ≤
        ∏ p ∈ S, ((12 / 11 : ℚ) * bump 3 (11/9) p * bump 5 (11/10) p *
          bump 7 (22/21) p) :=
      Finset.prod_le_prod (fun p _ => by positivity) point
    _ = (12 / 11 : ℚ)^S.card * (∏ p ∈ S, bump 3 (11/9) p) *
        (∏ p ∈ S, bump 5 (11/10) p) * (∏ p ∈ S, bump 7 (22/21) p) := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ (12 / 11 : ℚ)^4 * (11/9) * (11/10) * (22/21) := by
      have nonneg (r : ℕ) (u : ℚ) (hu : 0 ≤ u) : 0 ≤ ∏ p ∈ S, bump r u p :=
        Finset.prod_nonneg (fun p _ => by dsimp [bump]; split <;> positivity)
      exact mul_le_mul
        (mul_le_mul (mul_le_mul base b3 (nonneg 3 _ (by norm_num)) (by positivity))
          b5 (nonneg 5 _ (by norm_num)) (by positivity))
        b7 (nonneg 7 _ (by norm_num)) (by positivity)
    _ = 768 / 385 := by norm_num

-- Append inside namespace UnitaryProgression after the three ingredient lemmas.
-- Required import in the assembled module: OMAReductions.R_Erdos1052_erdos_1052_R1
open Finset

/-- At least five odd prime divisors lie outside 1 mod 2a for a large binary exponent. -/
theorem five_off_progression {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 4096 ≤ n.factorization 2) :
    let a := n.factorization 2
    let S := (n.primeFactors.erase 2).filter (fun p => p % (2 * a) = 1)
    5 ≤ ((n.primeFactors.erase 2) \ S).card := by
  classical
  let a := n.factorization 2
  let O := n.primeFactors.erase 2
  let S := O.filter (fun p => p % (2 * a) = 1)
  let E := O \ S
  let Q := fun p : ℕ => p ^ n.factorization p
  let F := fun p : ℕ => 1 + 1 / (Q p : ℚ)
  change 5 ≤ E.card
  have ha' : 4096 ≤ a := ha
  have ha0 : 0 < a := by omega
  have hmod : 1 < 2 * a := by omega
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact ha0.ne'
  have hSsub : S ⊆ O := Finset.filter_subset _ _
  have hpQ {p : ℕ} (hp : p ∈ O) : p.Prime ∧ p ≠ 2 ∧ p ≤ Q p := by
    obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hpn
    exact ⟨hprime, hp2,
      Nat.le_pow (hprime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hpn))⟩
  have hsc : S.card ≤ a + 1 := by
    have hO : O = n.primeFactors.filter (fun p => p ≠ 2) := by
      ext p
      simp [O, and_comm]
    have hR := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
    have hv : a = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    have hOc : O.card ≤ a + 1 := by
      rw [hO, hv]
      exact hR
    exact (Finset.card_le_card hSsub).trans hOc
  have hmass : (∏ p ∈ S, F p) ^ a ≤ (S.card : ℚ) + 1 := by
    apply progression_finset a ha0 S Q
    intro p hp
    have hm : p ∈ O ∧ p % (2 * a) = 1 := Finset.mem_filter.mp hp
    obtain ⟨hpo, hres⟩ := hm
    obtain ⟨hprime, _, hle⟩ := hpQ hpo
    refine ⟨hprime.one_lt, ?_, hle⟩
    change p % (2 * a) = 1 % (2 * a)
    exact hres.trans (Nat.mod_eq_of_lt hmod).symm
  have hnum : (∏ p ∈ n.primeFactors, (1 + (Q p : ℚ))) = 2 * (n : ℚ) := by
    have h : (∏ p ∈ n.primeFactors, (1 + Q p)) = 2 * n :=
      OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
    exact_mod_cast h
  have hden : (∏ p ∈ n.primeFactors, (Q p : ℚ)) = (n : ℚ) := by
    have h : (∏ p ∈ n.primeFactors, Q p) = n :=
      OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0
    exact_mod_cast h
  have hprod : (∏ p ∈ n.primeFactors, F p) = 2 := by
    have heq : ∀ p ∈ n.primeFactors, F p = (1 + (Q p : ℚ)) / (Q p : ℚ) := by
      intro p hp
      have hnat : 0 < Q p := pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
      have hq : (Q p : ℚ) ≠ 0 := by exact_mod_cast hnat.ne'
      dsimp only [F]
      rw [add_div, div_self hq, add_comm]
    rw [Finset.prod_congr rfl heq, Finset.prod_div_distrib, hnum, hden]
    have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
    exact mul_div_cancel_right₀ _ hnq
  have hbalance : (1 + 1 / (2 : ℚ) ^ a) * (∏ p ∈ E, F p) * (∏ p ∈ S, F p) = 2 := by
    have htwo : F 2 = 1 + 1 / (2 : ℚ) ^ a := by simp [F, Q, a]
    rw [← htwo, mul_assoc]
    calc
      F 2 * ((∏ p ∈ E, F p) * ∏ p ∈ S, F p) = F 2 * ∏ p ∈ O, F p :=
        congrArg (F 2 * ·) (Finset.prod_sdiff hSsub)
      _ = ∏ p ∈ n.primeFactors, F p := Finset.mul_prod_erase _ F h2
      _ = 2 := hprod
  by_contra hbad
  have hsmall : (∏ p ∈ E, F p) ≤ 768 / 385 := by
    apply four_odd_upper E Q (by omega)
    intro p hp
    exact hpQ (Finset.mem_sdiff.mp hp).1
  have hnonneg (T : Finset ℕ) : 0 ≤ ∏ p ∈ T, F p :=
    Finset.prod_nonneg fun p _ => by dsimp only [F]; positivity
  exact large_exponent_contradiction ha' hsc _ _ (hnonneg E) (hnonneg S)
    hsmall hmass hbalance

/-- A second-order Bernoulli bound, with the remainder on the correct side. -/
private lemma bernoulli_two (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    1+(n:ℝ)*x+(n:ℝ)*((n:ℝ)-1)/2*x^2 ≤ (1+x)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (1+x) n]
    push_cast
    have remain : 0 ≤ (n:ℝ)*((n:ℝ)-1) := by
      cases n with
      | zero => norm_num
      | succ k =>
        push_cast
        simpa using (mul_nonneg (by positivity : (0:ℝ) ≤ (k:ℝ)+1) (Nat.cast_nonneg k))
    have third := mul_nonneg remain (pow_nonneg hx 3)
    have step := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1+x)
    nlinarith only [third,step]

/-- A uniform gap in the off-progression abundancy forces a uniform,
explicit upper bound on the binary exponent. -/
theorem exponent_gap_bound {a s : ℕ} (ha : 2 ≤ a) (hs : s ≤ a+1)
    (U V δ : ℝ) (hV : 0 ≤ V) (hd : 0 < δ) (hU : U ≤ 2-δ)
    (hmass : V^a ≤ (s:ℝ)+1) (hbal : (1+1/(2:ℝ)^a)*U*V = 2) :
    (a:ℝ)*δ^2 ≤ 64 := by
  have binNat (n : ℕ) : 2*n ≤ 2^n := by
    induction n with
    | zero => decide
    | succ n ih =>
      cases n with
      | zero => decide
      | succ k => rw [pow_succ]; omega
  let C : ℝ := 1+1/(2:ℝ)^a
  have hC : 0 < C := by dsimp [C]; positivity
  have hbinary : C^a ≤ 2 := by
    have h := factor_at_rank (show 0<a by omega) (by decide : 0 < 1)
      (p:=2^a) (by simpa using binNat a)
    norm_num at h
    dsimp [C]
    rw [one_div]
    have lifted := (Rat.cast_le (K:=ℝ)).mpr h
    push_cast at lifted
    exact lifted
  have hprod := mul_nonneg hC.le hV
  change C*U*V = 2 at hbal
  have hupper : 2 ≤ (2-δ)*(C*V) := by
    calc
      2 = U*(C*V) := by linarith only [hbal]
      _ ≤ _ := mul_le_mul_of_nonneg_right hU hprod
  have hone : 1 ≤ C*V := by nlinarith only [hupper, mul_nonneg hd.le hprod]
  have hlow : 1+δ/2 ≤ C*V := by nlinarith only [hupper,mul_le_mul_of_nonneg_left hone hd.le]
  have hp := pow_le_pow_left₀ (by positivity : (0:ℝ)≤1+δ/2) hlow a
  rw [mul_pow] at hp
  have hm := hp.trans (mul_le_mul hbinary hmass (pow_nonneg hV a) (by norm_num))
  have hal : (2:ℝ) ≤ a := by exact_mod_cast ha
  have hsl : (s:ℝ) ≤ a+1 := by exact_mod_cast hs
  have hB := bernoulli_two (δ/2) (by positivity) a
  have aPos : (0:ℝ)<a := by linarith
  apply (le_of_mul_le_mul_left ?_ aPos : (a:ℝ)*δ^2 ≤ 64)
  have sq : (a:ℝ) ≤ 2*((a:ℝ)-1) := by linarith
  have aa := mul_le_mul_of_nonneg_left sq (mul_nonneg aPos.le (sq_nonneg δ))
  nlinarith only [aa, hB, hm, hsl, hal, mul_nonneg aPos.le hd.le]
-- Assemble inside namespace UnitaryProgression, after the gap and polynomial bounds.
open Finset

/-- Odd prime factors outside the residue class 1 modulo twice the binary exponent. -/
noncomputable def offProgressionPrimes (n : ℕ) : Finset ℕ :=
  let O := n.primeFactors.erase 2
  O \ O.filter (fun p => p % (2 * n.factorization 2) = 1)

/-- A fixed cap on the exceptional primes uniformly bounds the binary exponent. -/
theorem bounded_exponent_of_bounded_off_progression (K : ℕ) :
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (offProgressionPrimes n).card ≤ K → n.factorization 2 ≤ A := by
  classical
  obtain ⟨δ, hd, hgap⟩ := UnitaryGap.uniform_gap K
  obtain ⟨M, hM⟩ := exists_nat_gt ((64 : ℝ) / δ^2)
  refine ⟨max 1 M, ?_⟩
  intro n hn hK
  let a := n.factorization 2
  let O := n.primeFactors.erase 2
  let S := O.filter (fun p => p % (2 * a) = 1)
  let E := O \ S
  let Q := fun p : ℕ => p ^ n.factorization p
  let F := fun p : ℕ => 1 + 1 / (Q p : ℚ)
  change E.card ≤ K at hK
  change a ≤ max 1 M
  by_cases hsmall : a ≤ 1
  · exact hsmall.trans (le_max_left _ _)
  have ha' : 2 ≤ a := by omega
  have ha0 : 0 < a := by omega
  have hmod : 1 < 2 * a := by omega
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact ha0.ne'
  have hSsub : S ⊆ O := Finset.filter_subset _ _
  have hpQ {p : ℕ} (hp : p ∈ O) : p.Prime ∧ p ≠ 2 ∧ p ≤ Q p := by
    obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hpn
    exact ⟨hprime, hp2,
      Nat.le_pow (hprime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hpn))⟩
  have hsc : S.card ≤ a + 1 := by
    have hO : O = n.primeFactors.filter (fun p => p ≠ 2) := by
      ext p
      simp [O, and_comm]
    have hR := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
    have hv : a = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    have hOc : O.card ≤ a + 1 := by
      rw [hO, hv]
      exact hR
    exact (Finset.card_le_card hSsub).trans hOc
  have hmass : (∏ p ∈ S, F p) ^ a ≤ (S.card : ℚ) + 1 := by
    apply progression_finset a ha0 S Q
    intro p hp
    have hm : p ∈ O ∧ p % (2 * a) = 1 := Finset.mem_filter.mp hp
    obtain ⟨hpo, hres⟩ := hm
    obtain ⟨hprime, _, hle⟩ := hpQ hpo
    refine ⟨hprime.one_lt, ?_, hle⟩
    change p % (2 * a) = 1 % (2 * a)
    exact hres.trans (Nat.mod_eq_of_lt hmod).symm
  have hnum : (∏ p ∈ n.primeFactors, (1 + (Q p : ℚ))) = 2 * (n : ℚ) := by
    have h : (∏ p ∈ n.primeFactors, (1 + Q p)) = 2 * n :=
      OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
    exact_mod_cast h
  have hden : (∏ p ∈ n.primeFactors, (Q p : ℚ)) = (n : ℚ) := by
    have h : (∏ p ∈ n.primeFactors, Q p) = n :=
      OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0
    exact_mod_cast h
  have hprod : (∏ p ∈ n.primeFactors, F p) = 2 := by
    have heq : ∀ p ∈ n.primeFactors, F p = (1 + (Q p : ℚ)) / (Q p : ℚ) := by
      intro p hp
      have hnat : 0 < Q p := pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
      have hq : (Q p : ℚ) ≠ 0 := by exact_mod_cast hnat.ne'
      dsimp only [F]
      rw [add_div, div_self hq, add_comm]
    rw [Finset.prod_congr rfl heq, Finset.prod_div_distrib, hnum, hden]
    have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
    exact mul_div_cancel_right₀ _ hnq
  have hbalance : (1 + 1 / (2 : ℚ) ^ a) * (∏ p ∈ E, F p) * (∏ p ∈ S, F p) = 2 := by
    have htwo : F 2 = 1 + 1 / (2 : ℚ) ^ a := by simp [F, Q, a]
    rw [← htwo, mul_assoc]
    calc
      F 2 * ((∏ p ∈ E, F p) * ∏ p ∈ S, F p) = F 2 * ∏ p ∈ O, F p :=
        congrArg (F 2 * ·) (Finset.prod_sdiff hSsub)
      _ = ∏ p ∈ n.primeFactors, F p := Finset.mul_prod_erase _ F h2
      _ = 2 := hprod
  let U := ∏ p ∈ E, F p
  let V := ∏ p ∈ S, F p
  have hone (T : Finset ℕ) : 1 ≤ ∏ p ∈ T, F p :=
    Finset.one_le_prod fun p _ => by
      dsimp only [F]
      exact le_add_of_nonneg_right (by positivity)
  have hV : (1 : ℚ) ≤ V := hone S
  have hU0 : (1 : ℚ) ≤ U := hone E
  change (1 + 1 / (2 : ℚ)^a) * U * V = 2 at hbalance
  have hU2 : U < 2 := by
    have hc : (1 : ℚ) < 1 + 1 / (2 : ℚ)^a := by
      have : (0 : ℚ) < 1 / (2 : ℚ)^a := by positivity
      linarith
    have hUV : (1 + 1 / (2 : ℚ)^a) * U > U := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hc (lt_of_lt_of_le zero_lt_one hU0)
    have hle := mul_le_mul_of_nonneg_left hV
      (mul_nonneg (zero_le_one.trans hc.le) (zero_le_one.trans hU0))
    linarith only [hUV, hle, hbalance]
  let L : List ℕ := E.toList.map Q
  have hlen : L.length ≤ K := by simpa [L] using hK
  have hpos (x : ℕ) (hx : x ∈ L) : 0 < x := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have hpO := (Finset.mem_sdiff.mp (Finset.mem_toList.mp hp)).1
    exact pow_pos (hpQ hpO).1.pos _
  have hlist : (L.map (fun (x : ℕ) => (1 : ℝ) + 1 / (x : ℝ))).prod = (U : ℝ) := by
    simp only [L, List.map_map, Function.comp_def, Finset.prod_map_toList]
    dsimp only [U, F]
    push_cast <;> rfl
  have hlt : (L.map (fun (x : ℕ) => (1 : ℝ) + 1 / (x : ℝ))).prod < 2 := by
    rw [hlist]
    exact_mod_cast hU2
  have hsmallU : (U : ℝ) ≤ 2 - δ := by
    rw [← hlist]
    exact hgap L hlen hpos hlt
  have hbalR : (1+1/(2 : ℝ)^a)*(U : ℝ)*(V : ℝ) = 2 := by
    have hb := congrArg (fun x : ℚ => (x : ℝ)) hbalance
    simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_one,
      Rat.cast_ofNat] using hb
  have hmassQ : V^a ≤ (S.card : ℚ)+1 := hmass
  have hmassR : (V : ℝ)^a ≤ (S.card : ℝ)+1 := by
    have hm : (((V^a : ℚ) : ℝ)) ≤ (((S.card : ℚ)+1 : ℚ) : ℝ) :=
      Rat.cast_le.mpr hmassQ
    simpa only [Rat.cast_pow, Rat.cast_add, Rat.cast_one, Rat.cast_natCast] using hm
  have hVR : (0 : ℝ) ≤ (V : ℝ) := by exact_mod_cast (zero_le_one.trans hV : (0 : ℚ) ≤ V)
  have hpoly := exponent_gap_bound ha' hsc (U : ℝ) (V : ℝ) δ hVR hd hsmallU hmassR hbalR
  have haR : (a : ℝ) < M :=
    ((le_div_iff₀ (sq_pos_of_pos hd)).mpr hpoly).trans_lt hM
  have haM : a < M := by exact_mod_cast haR
  exact haM.le.trans (le_max_right _ _)

/-- The unrestricted unitary-perfect predicate, with only the exception count bounded. -/
theorem finite_bounded_off_progression (K : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ (offProgressionPrimes n).card ≤ K}.Finite := by
  obtain ⟨A, hA⟩ := bounded_exponent_of_bounded_off_progression K
  refine ((Set.finite_Iic (A+2)).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k).subset ?_
  intro n hn
  change Erdos1052.IsUnitaryPerfect n ∧ (offProgressionPrimes n).card ≤ K at hn
  obtain ⟨hu, hk⟩ := hn
  have hb := hA n hu hk
  rw [Nat.factorization_def n Nat.prime_two] at hb
  exact Set.mem_biUnion (x := n.primeFactors.card)
    (Set.mem_Iic.mpr ((OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le hu).trans
      (Nat.add_le_add_right hb 2))) ⟨hu, rfl⟩

/-- Along any sequence with binary exponent tending to infinity, the exceptional
odd-prime count also tends to infinity. -/
theorem off_progression_tendsto {N : ℕ → ℕ} (hu : ∀ i, Erdos1052.IsUnitaryPerfect (N i))
    (ha : Filter.Tendsto (fun i => (N i).factorization 2) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun i => (offProgressionPrimes (N i)).card) Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop_atTop.mpr
  intro K
  obtain ⟨A, hA⟩ := bounded_exponent_of_bounded_off_progression K
  obtain ⟨i, hi⟩ := Filter.tendsto_atTop_atTop.mp ha (A+1)
  refine ⟨i, fun j hj => ?_⟩
  by_contra! h
  have := hA (N j) (hu j) h.le
  have := hi j hj
  omega

/-- Odd prime divisors of n whose base does not divide the binary successor. -/
def offSeedPrimes (n : ℕ) : Finset ℕ :=
  (n.primeFactors.erase 2).filter fun p => ¬ p ∣ 2^(n.factorization 2)+1

private lemma prime_exponent_seed {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (ha : a.Prime) (ha2 : a ≠ 2) (hseed : p ∣ 2^a+1) :
    p ≡ 1 [MOD 2*a] := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact a.Prime := ⟨ha⟩
  have hodd := ha.odd_of_ne_two ha2
  have htw : (2 : ZMod p)^a = -1 := by
    apply eq_neg_iff_add_eq_zero.mpr
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ p).mpr hseed
  have hpwr : (-(2 : ZMod p))^a=1 := by rw [hodd.neg_pow,htw,neg_neg]
  have hone : -(2 : ZMod p) ≠ 1 := by
    intro h
    have hz : ((3:ℕ) : ZMod p) = 0 := by push_cast; linear_combination -h
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff 3 p).mp hz))
  have hnonzero : -(2 : ZMod p) ≠ 0 := by
    intro h
    rw [h,zero_pow ha.ne_zero] at hpwr
    exact zero_ne_one hpwr
  have hord := ZMod.orderOf_dvd_card_sub_one hnonzero
  rw [orderOf_eq_prime hpwr hone] at hord
  have he : 2 ∣ p-1 := by have ⟨k,hk⟩ := hp.odd_of_ne_two hp2; omega
  exact ((Nat.modEq_iff_dvd' hp.one_le).mpr
    ((Nat.coprime_two_left.mpr hodd).mul_dvd_of_dvd_of_dvd he hord)).symm

/-- In the prime-exponent and power-of-two-exponent families, only 3 can
be a seed prime outside the distinguished progression. -/
private lemma off_subset {n : ℕ} (shape : (n.factorization 2).Prime ∨
    ∃ t : ℕ, n.factorization 2 = 2^t) :
    offProgressionPrimes n ⊆ insert 3 (offSeedPrimes n) := by
  intro p hp
  let a := n.factorization 2
  change p ∈ (n.primeFactors.erase 2) \ (n.primeFactors.erase 2).filter _ at hp
  obtain ⟨ho,hnprog⟩ := mem_sdiff.mp hp
  obtain ⟨hp2,hpn⟩ := mem_erase.mp ho
  have hprime := Nat.prime_of_mem_primeFactors hpn
  by_cases hp3 : p=3
  · simp [hp3]
  apply mem_insert_of_mem
  refine mem_filter.mpr ⟨ho,?_⟩
  intro hseed
  have hpow {t : ℕ} (ht : a=2^t) : p ≡ 1 [MOD 2*a] := by
    obtain ⟨k,he⟩ := Nat.pow_pow_add_primeFactors_one_lt hprime hp2 (ht ▸ hseed : p ∣ 2^(2^t)+1)
    rw [ht,he,pow_succ']
    simp [Nat.ModEq]
  have modeq : p ≡ 1 [MOD 2*a] := by
    rcases shape with hprimeA | ⟨t,ht⟩
    · by_cases h2 : a=2
      · exact hpow (t:=1) (by simpa using h2)
      · exact prime_exponent_seed hprime hp2 hp3 hprimeA h2 hseed
    · exact hpow ht
  have ha : 0<a := by
    rcases shape with h | ⟨t,h⟩
    · exact h.pos
    · dsimp [a]; rw [h]; positivity
  exact hnprog (mem_filter.mpr ⟨ho, by
    change p%(2*a)=1
    change p%(2*a)=1%(2*a) at modeq
    rwa [Nat.mod_eq_of_lt (show 1<2*a by omega)] at modeq⟩)

/-- With the exponent prime or a power of two, a cap on the number of
odd prime bases outside the actual seed now suffices for finiteness. -/
theorem finite_bounded_off_seed (K : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ (offSeedPrimes n).card ≤ K ∧
        ((n.factorization 2).Prime ∨ ∃ t : ℕ, n.factorization 2 = 2^t)}.Finite := by
  apply (finite_bounded_off_progression (K+1)).subset
  intro n hn
  obtain ⟨hu,hk,hs⟩ := hn
  exact ⟨hu, (card_le_card (off_subset hs)).trans
    ((card_insert_le 3 _).trans (Nat.add_le_add_right hk 1))⟩

end UnitaryProgression
#print axioms UnitaryProgression.finite_bounded_off_seed

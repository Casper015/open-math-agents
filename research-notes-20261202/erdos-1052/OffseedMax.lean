import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib
namespace SeedCost

/-- An odd prime dividing the seed contributes at most two powers of two
to its component sum, for every exponent. The quadratic reciprocity step
follows the proof of the seed-prime exclusion in the Erdős 1052 R14 reduction. -/
theorem seed_cost_two {a p e : ℕ} (ha : 0 < a) (hp : p.Prime) (hn2 : p ≠ 2)
    (hs : p ∣ 2 ^ a + 1) : (p ^ e + 1).factorization 2 ≤ 2 := by
  have h7 : p % 8 ≠ 7 := by
    intro h
    letI : Fact p.Prime := ⟨hp⟩
    have sq := (ZMod.exists_sq_eq_two_iff (p := p) hn2).2 (Or.inr h)
    have hz : (2 : ZMod p) ^ a + 1 = 0 := by
      simpa using (ZMod.natCast_eq_zero_iff _ p).mpr hs
    have he : (2 : ZMod p) ^ a = -1 := by linear_combination hz
    have hneg := sq.pow a
    rw [he] at hneg
    have h4 := ZMod.exists_sq_eq_neg_one_iff.mp hneg
    omega
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hn2)
  have hres : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 := by omega
  have hsq : (p % 8 * (p % 8)) % 8 = 1 := by
    rcases hres with h | h | h <;> rw [h] <;> decide
  have powers (k : ℕ) : p ^ k % 8 = 1 ∨ p ^ k % 8 = p % 8 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h | h
      · exact Or.inr (by simp only [h, one_mul, Nat.mod_mod])
      · exact Or.inl (by simpa only [h] using hsq)
  by_contra! hbig
  have hd : 2 ^ 3 ∣ p ^ e + 1 :=
    (pow_dvd_pow 2 (show 3 ≤ (p ^ e + 1).factorization 2 by omega)).trans
      (Nat.ordProj_dvd (p ^ e + 1) 2)
  have hz : (p ^ e + 1) % 8 = 0 := Nat.mod_eq_zero_of_dvd hd
  rcases powers e with h | h <;> omega

end SeedCost

namespace SeedCost
open Finset

/-- A prime 1 modulo 4 costs at most one binary valuation unit. -/
private theorem cost_one {p e : ℕ} (h : p ≡ 1 [MOD 4]) :
    (p^e+1).factorization 2 ≤ 1 := by
  by_contra! bad
  have dv : 2^2 ∣ p^e+1 := (pow_dvd_pow 2 (by omega : 2 ≤ (p^e+1).factorization 2)).trans
    (Nat.ordProj_dvd _ 2)
  have val : (p^e+1)%4=0 := Nat.mod_eq_zero_of_dvd dv
  have one : p^e ≡ 1 [MOD 4] := by simpa using h.pow e
  change p^e%4 = 1%4 at one
  omega

private theorem seven_not_seed (a : ℕ) : ¬ 7 ∣ 2^a+1 := by
  intro dv
  have hz : (2 : ZMod 7)^a+1=0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ 7).mpr dv
  have hr : (2 : ZMod 7)^a = 2^(a%3) := by
    conv_lhs => rw [← Nat.mod_add_div a 3, pow_add, pow_mul,
      show (2 : ZMod 7)^3=1 by decide, one_pow,mul_one]
  rw [hr] at hz
  have lim := Nat.mod_lt a (by decide : 0<3)
  generalize a % 3 = j at hz lim
  have test : ∀ j : Fin 3, (2:ZMod 7)^j.val+1 ≠ 0 := by decide
  exact test ⟨j,lim⟩ hz

/-- The two small exceptional bases are charged at most 16/3 and 16/11
times their own mass; all other seed bases absorb twice their binary cost. -/
theorem seed_budget {a : ℕ} (ha : 0<a) (S : Finset ℕ) (e : ℕ → ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ p≠2 ∧ p∣2^a+1) :
    2*(∑ p∈S, (p^(e p)+1).factorization 2) ≤ a+3 := by
  let cost p := (p^(e p)+1).factorization 2
  let bump (r : ℕ) (c : ℚ) (p : ℕ) := if p=r then c else 1
  have bumpBound (r : ℕ) (c : ℚ) (hc : 1 ≤ c) : (∏ p∈S, bump r c p) ≤ c := by
    change (∏ p∈S, if p=r then c else 1) ≤ c
    rw [prod_ite_eq' S r (fun _ => c)]
    split_ifs <;> first | exact le_rfl | exact hc
  have ub p (h : p∈S) : (4:ℚ)^(cost p) ≤ (p:ℚ)*bump 3 (16/3) p*bump 11 (16/11) p := by
    obtain ⟨prime,odd,seed⟩ := hs p h
    have small : cost p ≤ 2 := seed_cost_two ha prime odd seed
    have four : (4:ℚ)^cost p ≤ 16 := by
      calc
        _ ≤ (4:ℚ)^2 := pow_le_pow_right₀ (by norm_num) small
        _ = _ := by norm_num
    by_cases h3 : p=3
    · subst p; exact four.trans_eq (by norm_num [bump])
    by_cases h11 : p=11
    · subst p; exact four.trans_eq (by norm_num [bump])
    simp only [bump, if_neg h3, if_neg h11, mul_one]
    by_cases hl : 16 ≤ p
    · exact four.trans (by exact_mod_cast hl)
    have no7 : p≠7 := by rintro rfl; exact seven_not_seed a seed
    have res : p=5 ∨ p=13 := by
      have options : ∀ x : Fin 16, x.val.Prime → x.val ≠ 2 → x.val ≠ 3 → x.val ≠ 7 → x.val ≠ 11 → x.val=5 ∨ x.val=13 := by decide
      exact options ⟨p,by omega⟩ prime odd h3 no7 h11
    have one : cost p ≤ 1 := by rcases res with rfl|rfl <;> exact cost_one (by decide)
    have enough : (4:ℚ)^cost p ≤ 4 := by simpa using
      (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤4) one)
    exact enough.trans (by rcases res with rfl|rfl <;> norm_num)
  have divrad : (∏ p∈S,p) ∣ 2^a+1 := by
    have sub : S ⊆ (2^a+1).primeFactors := fun p hp =>
      (hs p hp).1.mem_primeFactors (hs p hp).2.2 (by positivity)
    exact (Finset.prod_dvd_prod_of_subset _ _ _ sub).trans (Nat.prod_primeFactors_dvd _)
  have mass : (∏ p∈S,(p:ℚ)) ≤ (2:ℚ)^a+1 := by
    have hnat := Nat.le_of_dvd (by positivity) divrad
    have hcast : ((∏ p∈S,p : ℕ) : ℚ) ≤ ((2^a+1 : ℕ) : ℚ) := by exact_mod_cast hnat
    push_cast at hcast
    exact hcast
  have bound : (4:ℚ)^(∑ p∈S,cost p) ≤ ((2:ℚ)^a+1)*(16/3)*(16/11) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    have h := Finset.prod_le_prod (fun i _ => by positivity) ub
    simp only [Finset.prod_mul_distrib] at h
    have nonneg (r : ℕ) (c : ℚ) (hc : 0≤c) : 0 ≤ ∏ p∈S,bump r c p :=
      prod_nonneg (fun p _ => by dsimp [bump]; split <;> positivity)
    exact h.trans (mul_le_mul
      (mul_le_mul mass (bumpBound 3 _ (by norm_num)) (nonneg _ _ (by norm_num)) (by positivity))
      (bumpBound 11 _ (by norm_num)) (nonneg _ _ (by norm_num)) (by positivity))
  have one : (1:ℚ) ≤ 2^a := one_le_pow₀ (by norm_num)
  have strict : (2:ℚ)^(2*(∑ p∈S,cost p)) < 2^(a+4) := by
    rw [pow_add, pow_mul]
    norm_num only [show (2:ℚ)^2 = 4 by norm_num, show (2:ℚ)^4=16 by norm_num]
    linarith only [one,bound]
  have hlt := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℚ)<2)).mp strict
  change 2*(∑p∈S,cost p) ≤ a+3
  omega
end SeedCost

namespace SeedCost

open Finset

/-- Binary cost contributed by odd prime-power components whose base does
not divide the successor of the binary component. -/
noncomputable def offseedCost (n : ℕ) : ℕ :=
  ∑ p ∈ (n.primeFactors.erase 2).filter (fun p => ¬ p ∣ 2 ^ n.factorization 2 + 1),
    (p ^ n.factorization p + 1).factorization 2

/-- Taking the valuation in the R1 Euler product and splitting the odd bases
by seed membership. The binary successor contributes zero when a is positive. -/
theorem exact_split {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < n.factorization 2) :
    (∑ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∣ 2 ^ n.factorization 2 + 1),
        (p ^ n.factorization p + 1).factorization 2) + offseedCost n = n.factorization 2 + 1 := by
  classical
  let v (p : ℕ) := (p ^ n.factorization p + 1).factorization 2
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact ha.ne'
  have powEven : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 ha.ne'
  have binZero : v 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have h0 := Nat.mod_eq_zero_of_dvd powEven
    have h1 := Nat.mod_eq_zero_of_dvd hd
    omega
  have bal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have total := congrArg (fun z : ℕ => z.factorization 2) bal
  rw [Nat.factorization_prod_apply (fun _ _ => by positivity),
    Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self] at total
  have sumAll : (∑ p ∈ n.primeFactors, v p) = n.factorization 2 + 1 := by
    simpa only [v, Nat.add_comm 1] using total
  have erase := Finset.sum_erase_add n.primeFactors v h2
  rw [binZero, add_zero, sumAll] at erase
  exact (Finset.sum_filter_add_sum_filter_not (n.primeFactors.erase 2)
    (fun p => p ∣ 2 ^ n.factorization 2 + 1) v).trans erase

/-- Every unitary perfect number spends at least half its binary exponent,
up to the additive unit, outside the actual seed. -/
theorem upper_from_offseed {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    n.factorization 2 ≤ 2 * offseedCost n + 1 := by
  classical
  by_cases ha : 0 < n.factorization 2
  · let S := (n.primeFactors.erase 2).filter (fun p => p ∣ 2 ^ n.factorization 2 + 1)
    have inside := seed_budget ha S (fun p => n.factorization p) (by
      intro p hp
      obtain ⟨ho,hd⟩ := Finset.mem_filter.mp hp
      obtain ⟨hn2,hm⟩ := Finset.mem_erase.mp ho
      exact ⟨Nat.prime_of_mem_primeFactors hm,hn2,hd⟩)
    have split := exact_split hn ha
    change (∑ p ∈ S, (p ^ n.factorization p + 1).factorization 2) +
      offseedCost n = n.factorization 2 + 1 at split
    omega
  · omega

/-- The binary successor accounts for all odd bases only in the solution 6. -/
theorem eq_six_of_offseedCost_eq_zero {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : offseedCost n = 0) : n = 6 := by
  classical
  have small := upper_from_offseed hn
  rw [hz] at small
  have seed {p : ℕ} (hm : p ∈ n.primeFactors) (h2 : p ≠ 2) :
      p ∣ 2 ^ n.factorization 2 + 1 := by
    by_contra h
    let E := (n.primeFactors.erase 2).filter (fun p => ¬ p ∣ 2 ^ n.factorization 2 + 1)
    have hp : p ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,hm⟩,h⟩
    have pr := Nat.prime_of_mem_primeFactors hm
    have evenSum : 2 ∣ p ^ n.factorization p + 1 :=
      even_iff_two_dvd.mp ((pr.odd_of_ne_two h2).pow.add_one)
    have positive := Nat.prime_two.factorization_pos_of_dvd
      (by positivity : p ^ n.factorization p + 1 ≠ 0) evenSum
    have bound : (p ^ n.factorization p + 1).factorization 2 ≤ offseedCost n :=
      Finset.single_le_sum (f := fun q => (q ^ n.factorization q + 1).factorization 2)
        (fun q (_ : q ∈ E) => Nat.zero_le _) hp
    omega
  have bal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have selfProd := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn.2.ne'
  rcases (show n.factorization 2 = 0 ∨ n.factorization 2 = 1 by omega) with h0 | h1
  · have empty : n.primeFactors = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have p2 : p ≠ 2 := by
        rintro rfl
        have := Nat.prime_two.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
        omega
      have hd := seed hp p2
      rw [h0,pow_zero] at hd
      exact p2 ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) Nat.prime_two).mp hd)
    rw [empty,Finset.prod_empty] at bal
    omega
  · have h2mem : 2 ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, h1]
      decide
    have choices {p : ℕ} (hp : p ∈ n.primeFactors) : p = 2 ∨ p = 3 := by
      by_cases h : p = 2
      · exact Or.inl h
      · have hd := seed hp h
        rw [h1,pow_one] at hd
        exact Or.inr ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp)
          (by decide : Nat.Prime 3)).mp hd)
    by_cases h3 : 3 ∈ n.primeFactors
    · have pair : n.primeFactors = {2,3} := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨choices, fun h => h.elim (fun e => e ▸ h2mem) (fun e => e ▸ h3)⟩
      rw [pair, Finset.prod_pair (by decide : (2 : ℕ) ≠ 3), h1, pow_one] at bal selfProd
      omega
    · have singleton : n.primeFactors = {2} := by
        ext p
        rw [Finset.mem_singleton]
        exact ⟨fun hp => (choices hp).resolve_right (fun e => h3 (e ▸ hp)),fun e => e ▸ h2mem⟩
      rw [singleton,Finset.prod_singleton,h1,pow_one] at bal
      omega

end SeedCost

namespace seedCost

noncomputable abbrev offseedCost := SeedCost.offseedCost

theorem upper_from_offseed {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    n.factorization 2 ≤ 2 * offseedCost n + 1 :=
  SeedCost.upper_from_offseed hn

theorem eq_six_of_offseedCost_eq_zero {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : offseedCost n = 0) : n = 6 :=
  SeedCost.eq_six_of_offseedCost_eq_zero hn hz

end seedCost

-- Append at top level after SeedTwo.part, with Mathlib available.
namespace SeedCost
open Finset

/-- If each charged seed prime costs at most two units, its total charge
is sublinear in the binary exponent, in an entirely integer formulation. -/
theorem dyadic_seed_cost_bound (a m : ℕ) (hm : 0 < m) (S : Finset ℕ)
    (cost : ℕ → ℕ) (hseed : S ⊆ (2^a + 1).primeFactors)
    (hcost : ∀ p ∈ S, cost p ≤ 2) :
    m * (∑ p ∈ S, cost p) ≤ a + 2*m*2^(2*m) := by
  classical
  let B : ℕ := 2^(2*m)
  let lo := S.filter (fun p => p < B)
  let hi := S \ lo
  have hlo : lo ⊆ S := Finset.filter_subset _ _
  have hilo {p : ℕ} (hp : p ∈ hi) : B ≤ p := by
    obtain ⟨hpS, hpl⟩ := Finset.mem_sdiff.mp hp
    exact le_of_not_gt (fun h => hpl (Finset.mem_filter.mpr ⟨hpS, h⟩))
  have hcard : lo.card ≤ B := by
    have hsub : lo ⊆ Finset.range B := fun p hp =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    simpa using Finset.card_le_card hsub
  have hlosum : (∑ p ∈ lo, cost p) ≤ 2*B := by
    calc
      _ ≤ ∑ _p ∈ lo, (2 : ℕ) := Finset.sum_le_sum (fun p hp => hcost p (hlo hp))
      _ = lo.card * 2 := by simp
      _ ≤ 2*B := by omega
  have hpow : 2^(m * (∑ p ∈ hi, cost p)) ≤ ∏ p ∈ hi, p := by
    rw [Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    have hm2 : m * cost p ≤ 2*m := by
      simpa only [Nat.mul_comm m 2] using
        Nat.mul_le_mul_left m (hcost p (Finset.mem_sdiff.mp hp).1)
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hm2).trans (hilo hp)
  have hsub : hi ⊆ (2^a + 1).primeFactors :=
    fun _ hp => hseed (Finset.mem_sdiff.mp hp).1
  have hdvd : (∏ p ∈ hi, p) ∣ 2^a+1 :=
    (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd _)
  have hseedSize : 2^(m * (∑ p ∈ hi, cost p)) ≤ 2^a+1 :=
    hpow.trans (Nat.le_of_dvd (Nat.succ_pos _) hdvd)
  have hhi : m * (∑ p ∈ hi, cost p) ≤ a := by
    by_cases ha : a = 0
    · have hB : 2 < B := by
        change 2 < 2^(2*m)
        calc
          2 < 2^(1+1 : ℕ) := by decide
          _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
      have he : hi = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        have hdiv := Nat.dvd_of_mem_primeFactors (hsub hp)
        have hle : p ≤ 2 := Nat.le_of_dvd (by decide) (by simpa [ha] using hdiv)
        have := hilo hp
        omega
      simp [he]
    · have htwo : 1 < 2^a := Nat.one_lt_pow ha (by decide)
      have hlt : 2^(m * (∑ p ∈ hi, cost p)) < 2^(a+1) := by
        rw [pow_succ]
        omega
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
      omega
  have split : (∑ p ∈ hi, cost p) + (∑ p ∈ lo, cost p) = ∑ p ∈ S, cost p :=
    Finset.sum_sdiff hlo
  calc
    _ = m * (∑ p ∈ hi, cost p) + m * (∑ p ∈ lo, cost p) := by rw [← split, Nat.mul_add]
    _ ≤ a + m*(2*B) := Nat.add_le_add hhi (Nat.mul_le_mul_left m hlosum)
    _ = _ := by dsimp [B]; ring

/-- Absorb the additive constant by applying the bound at twice the requested scale. -/
theorem dyadic_seed_cost_eventual (a m : ℕ) (hm : 0 < m)
    (ha : 4*m * 2^(4*m) ≤ a) (S : Finset ℕ) (cost : ℕ → ℕ)
    (hseed : S ⊆ (2^a+1).primeFactors) (hcost : ∀ p ∈ S, cost p ≤ 2) :
    m * (∑ p ∈ S, cost p) ≤ a := by
  have h := dyadic_seed_cost_bound a (2*m) (by omega) S cost hseed hcost
  rw [show 2*(2*m) = 4*m by omega, Nat.mul_assoc 2 m] at h
  omega

/-- The seed charge for the actual component exponents of n. -/
def sumSeedCost (n : ℕ) : ℕ :=
  ∑ p ∈ (2^(n.factorization 2)+1).primeFactors, (p^(n.factorization p)+1).factorization 2

/-- This inequality uses no unitary-perfection hypothesis. -/
theorem sumSeedCost_bound (n m : ℕ) (hm : 0 < m) :
    m * sumSeedCost n ≤ n.factorization 2 + 2*m*2^(2*m) := by
  unfold sumSeedCost
  apply dyadic_seed_cost_bound (n.factorization 2) m hm _
    (fun p => (p^(n.factorization p)+1).factorization 2) (fun _ h => h)
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hdiv := Nat.dvd_of_mem_primeFactors hp
  by_cases ha : n.factorization 2 = 0
  · have h2 : p ∣ 2 := by simpa [ha] using hdiv
    have heq := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp h2
    subst p
    simp [ha, Nat.prime_two.factorization_self]
  · have hodd : ¬ 2 ∣ 2^(n.factorization 2)+1 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero ha
      rw [hk, pow_succ]
      simp
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact hodd hdiv
    exact seed_cost_two (Nat.pos_of_ne_zero ha) hprime hp2 hdiv

theorem sumSeedCost_eventual (n m : ℕ) (hm : 0 < m)
    (ha : 4*m * 2^(4*m) ≤ n.factorization 2) : m * sumSeedCost n ≤ n.factorization 2 := by
  have h := sumSeedCost_bound n (2*m) (by omega)
  rw [show 2*(2*m) = 4*m by omega, Nat.mul_assoc 2 m] at h
  omega

end SeedCost

#print axioms SeedCost.seed_cost_two
#print axioms SeedCost.seed_budget
#print axioms SeedCost.upper_from_offseed
#print axioms SeedCost.eq_six_of_offseedCost_eq_zero
#print axioms SeedCost.sumSeedCost_eventual

namespace SeedCost

open Finset

/- The next two valuation formulas are from @peters's merged Erdős 1052
R14 reduction, odd_power_valuation and even_power_valuation. -/
private theorem odd_power_cost {p e : ℕ} (hp : Odd p) (he : Odd e) :
    padicValNat 2 (p ^ e + 1) = padicValNat 2 (p + 1) := by
  have hpn : ¬ (2 : ℤ) ∣ (p : ℤ) := by
    exact_mod_cast hp.not_two_dvd_nat
  have hen : ¬ (2 : ℤ) ∣ (e : ℤ) := by
    exact_mod_cast he.not_two_dvd_nat
  have hsum : (2 : ℤ) ∣ (p : ℤ) - (-1) := by
    simpa using (show (2 : ℤ) ∣ ((p + 1 : ℕ) : ℤ) by
      exact_mod_cast hp.add_one.two_dvd)
  have h := emultiplicity_pow_sub_pow_of_prime Int.prime_two hsum hpn hen
  have hcast : emultiplicity (2 : ℕ) (p ^ e + 1) =
      emultiplicity (2 : ℕ) (p + 1) := by
    rw [← Int.natCast_emultiplicity, ← Int.natCast_emultiplicity]
    simpa [he.neg_pow] using h
  have hleft : p ^ e + 1 ≠ 0 := by omega
  have hright : p + 1 ≠ 0 := by omega
  rw [← padicValNat_eq_emultiplicity hleft,
    ← padicValNat_eq_emultiplicity hright] at hcast
  exact_mod_cast hcast

private theorem even_power_cost {p e : ℕ} (hp : Odd p) (he : Even e) :
    padicValNat 2 (p ^ e + 1) = 1 := by
  obtain ⟨k, rfl⟩ := he
  have hsq : (p ^ k) ^ 2 % 4 = 1 := by
    exact_mod_cast Int.sq_mod_four_eq_one_of_odd
      (show Odd ((p ^ k : ℕ) : ℤ) by exact_mod_cast hp.pow)
  have hmod : (p ^ (k + k) + 1) % 4 = 2 := by
    rw [show k + k = k * 2 by omega, pow_mul, Nat.add_mod, hsq]
  have h0 : p ^ (k + k) + 1 ≠ 0 := by omega
  have hlo : 1 ≤ padicValNat 2 (p ^ (k + k) + 1) :=
    (padicValNat_dvd_iff_le h0).mp (by simpa using hp.pow.add_one.two_dvd)
  have hhi : ¬ 2 ≤ padicValNat 2 (p ^ (k + k) + 1) := by
    intro h
    have hd : 4 ∣ p ^ (k + k) + 1 := (padicValNat_dvd_iff_le h0).mpr h
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  omega

/-- Valuation of an arbitrary odd-base component is maximal for exponent one. -/
theorem component_cost_le_base {p : ℕ} (hp : Odd p) (e : ℕ) :
    (p ^ e + 1).factorization 2 ≤ (p + 1).factorization 2 := by
  rw [Nat.factorization_def _ Nat.prime_two, Nat.factorization_def _ Nat.prime_two]
  rcases Nat.even_or_odd e with he | he
  · rw [even_power_cost hp he]
    exact one_le_padicValNat_of_dvd (Nat.succ_ne_zero p) (even_iff_two_dvd.mp hp.add_one)
  · exact (odd_power_cost hp he).le

/-- Bound total cost using only the odd off-seed bases, irrespective of multiplicity. -/
theorem actual_cost_le_base_cost (n : ℕ) :
    offseedCost n ≤
      ∑ p ∈ (n.primeFactors.erase 2).filter (fun p => ¬ p ∣ 2 ^ n.factorization 2 + 1),
        (p + 1).factorization 2 := by
  classical
  unfold offseedCost
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hp).1
  exact component_cost_le_base ((Nat.prime_of_mem_primeFactors hmem).odd_of_ne_two hne) _

theorem upper_from_offseed_bases {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    n.factorization 2 ≤
      2 * (∑ p ∈ (n.primeFactors.erase 2).filter (fun p => ¬ p ∣ 2 ^ n.factorization 2 + 1),
        (p + 1).factorization 2) + 1 := by
  have h := upper_from_offseed hn
  have b := actual_cost_le_base_cost n
  omega

end SeedCost

-- Append at top level with Mathlib imported.
namespace SeedCost

open Finset

/-- The factorial retains the exact 2-adic capacity of the interval of possible
quotients after removing the first b powers of two. -/
theorem base_cost_cutoff_factorial (S : Finset ℕ) (P b : ℕ) (hs : ∀ p ∈ S, p ≤ P) :
    (∑ p ∈ S, (p+1).factorization 2) ≤
      b*S.card + ((P+1)/2^b).factorial.factorization 2 := by
  classical
  let v := fun p : ℕ => (p+1).factorization 2
  let H := S.filter (fun p => b < v p)
  let q := fun p : ℕ => (p+1)/2^b
  let M := (P+1)/2^b
  have hd (p : ℕ) (hp : p ∈ H) : 2^b ∣ p+1 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr
      (Finset.mem_filter.mp hp).2.le
  have recover (p : ℕ) (hp : p ∈ H) : q p * 2^b = p+1 :=
    Nat.div_mul_cancel (hd p hp)
  have hinj : Set.InjOn q (↑H : Set ℕ) := by
    intro x hx y hy hxy
    have h := congrArg (fun z : ℕ => z * 2^b) hxy
    change q x * 2^b = q y * 2^b at h
    rw [recover x hx, recover y hy] at h
    omega
  have hsub : H.image q ⊆ Finset.Ico 1 (M+1) := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    have hpos : 0 < q p :=
      Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos p) (hd p hp)) (by positivity)
    have hle : q p ≤ M :=
      Nat.div_le_div_right (Nat.succ_le_succ (hs p (Finset.mem_filter.mp hp).1))
    exact Finset.mem_Ico.mpr ⟨hpos, Nat.lt_succ_of_le hle⟩
  have hvalue (p : ℕ) (hp : p ∈ H) : v p - b = (q p).factorization 2 := by
    change (p+1).factorization 2 - b = ((p+1)/2^b).factorization 2
    rw [Nat.factorization_div (hd p hp), Finsupp.tsub_apply,
      Nat.factorization_pow_self Nat.prime_two]
  have hrestrict : (∑ p ∈ H, (v p - b)) = ∑ p ∈ S, (v p - b) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hnot
    exact Nat.sub_eq_zero_of_le (le_of_not_gt (fun h => hnot (Finset.mem_filter.mpr ⟨hp, h⟩)))
  have htail : (∑ p ∈ S, (v p - b)) ≤ M.factorial.factorization 2 := by
    calc
      _ = ∑ p ∈ H, (v p - b) := hrestrict.symm
      _ = ∑ p ∈ H, (q p).factorization 2 := Finset.sum_congr rfl hvalue
      _ = ∑ y ∈ H.image q, y.factorization 2 := by rw [Finset.sum_image hinj]
      _ ≤ ∑ y ∈ Finset.Ico 1 (M+1), y.factorization 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      _ = M.factorial.factorization 2 := by
        rw [← Finset.prod_Ico_id_eq_factorial M]
        exact (Nat.factorization_prod_apply (g := fun y : ℕ => y)
          (fun y hy => (show 0 < y from (Finset.mem_Ico.mp hy).1).ne')).symm
  calc
    _ ≤ ∑ p ∈ S, (b + (v p - b)) :=
      Finset.sum_le_sum (fun p _ => by change v p ≤ b + (v p - b); omega)
    _ = b*S.card + ∑ p ∈ S, (v p - b) := by simp [Finset.sum_add_distrib, Nat.mul_comm]
    _ ≤ _ := Nat.add_le_add_left htail _

theorem base_cost_cutoff (S : Finset ℕ) (P b : ℕ) (hs : ∀ p ∈ S, p ≤ P) :
    (∑ p ∈ S, (p+1).factorization 2) ≤ b*S.card + (P+1)/2^b := by
  apply (base_cost_cutoff_factorial S P b hs).trans
  apply Nat.add_le_add_left
  simpa using Nat.factorization_factorial_le_div_pred Nat.prime_two ((P+1)/2^b)

end SeedCost

namespace SeedCost
-- Import Mathlib.NumberTheory.Chebyshev and insert inside namespace SeedCost.
open Filter in
theorem prime_count_sparse (t : ℕ) :
    ∃ N : ℕ, ∀ P ≥ N, t * P.primeCounting ≤ P := by
  let C : ℝ := Real.log 4 + 1
  have hcast : Tendsto (fun P : ℕ => (P : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hcount := hcast.eventually
    (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one)
  have hlog := (Real.tendsto_log_atTop.comp hcast).eventually
    (eventually_gt_atTop (max 0 ((t : ℝ) * C)))
  apply eventually_atTop.mp
  filter_upwards [hcount, hlog] with P hP hlarge
  change max 0 ((t : ℝ) * C) < Real.log (P : ℝ) at hlarge
  have hpos : 0 < Real.log (P : ℝ) := (le_max_left _ _).trans_lt hlarge
  have hcoef : (t : ℝ) * C ≤ Real.log (P : ℝ) := (le_max_right _ _).trans hlarge.le
  have hπ : (P.primeCounting : ℝ) ≤ C * (P : ℝ) / Real.log (P : ℝ) := by
    simpa only [C, Nat.floor_natCast] using hP
  have hreal : (t : ℝ) * (P.primeCounting : ℝ) ≤ (P : ℝ) := by
    calc
      _ ≤ (t : ℝ) * (C * (P : ℝ) / Real.log (P : ℝ)) :=
        mul_le_mul_of_nonneg_left hπ (Nat.cast_nonneg t)
      _ = ((t : ℝ) * C) * (P : ℝ) / Real.log (P : ℝ) := by
        rw [← mul_div_assoc, ← mul_assoc]
      _ ≤ (P : ℝ) := (div_le_iff₀ hpos).mpr (by
        rw [mul_comm (P : ℝ) (Real.log (P : ℝ))]
        exact mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg P))
  exact_mod_cast hreal

end SeedCost
namespace SeedCost

open Finset

/-- Odd prime divisors outside the prime factors of the binary successor. -/
noncomputable def offseedBases (n : ℕ) : Finset ℕ :=
  (n.primeFactors.erase 2).filter (fun p => ¬ p ∣ 2 ^ n.factorization 2 + 1)

/-- Maximum of the off-seed bases, with value zero for the empty set. -/
noncomputable def offseedMax (n : ℕ) : ℕ := (offseedBases n).sup id

private theorem offseed_le_max {n p : ℕ} (hp : p ∈ offseedBases n) : p ≤ offseedMax n :=
  Finset.le_sup (f := id) hp

theorem offseed_cost_cutoff (n b : ℕ) : offseedCost n ≤
    b * (offseedMax n).primeCounting + (offseedMax n + 1) / 2^b := by
  let S := offseedBases n
  let P := offseedMax n
  have hs : ∀ p ∈ S, p ≤ P := fun _ hp => offseed_le_max hp
  have hsub : S ⊆ Nat.primesLE P := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨hs p hp, Nat.prime_of_mem_primeFactors
      (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2⟩
  have hc : S.card ≤ P.primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact Finset.card_le_card hsub
  exact (actual_cost_le_base_cost n).trans ((base_cost_cutoff S P b hs).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left b hc) _))

/-- The largest odd non-seed prime eventually exceeds each fixed multiple
of the exponent of two, uniformly among unitary perfect numbers. -/
theorem offseed_max_growth (m : ℕ) : ∃ A : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n → A ≤ n.factorization 2 →
      m * n.factorization 2 ≤ offseedMax n := by
  let k := 8*m
  obtain ⟨N, hN⟩ := prime_count_sparse (k*k)
  refine ⟨2 * max N (2*m) + 4, ?_⟩
  intro n hn ha
  let P := offseedMax n
  let B := offseedCost n
  let a := n.factorization 2
  have hupper : a ≤ 2*B+1 := upper_from_offseed hn
  have hcrude : B ≤ P+1 := by simpa [B, P] using offseed_cost_cutoff n 0
  change 2*max N (2*m)+4 ≤ a at ha
  have hP : max N (2*m) ≤ P := by omega
  have hπ : (k*k)*P.primeCounting ≤ P := hN P ((le_max_left ..).trans hP)
  have htail : k*((P+1)/2^k) ≤ P+1 := by
    calc
      _ ≤ 2^k*((P+1)/2^k) := Nat.mul_le_mul_right _ k.lt_two_pow_self.le
      _ ≤ P+1 := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have hcap : k*B ≤ P+(P+1) := by
    calc
      _ ≤ k*(k*P.primeCounting+(P+1)/2^k) := Nat.mul_le_mul_left k (offseed_cost_cutoff n k)
      _ = (k*k)*P.primeCounting + k*((P+1)/2^k) := by ring
      _ ≤ _ := Nat.add_le_add hπ htail
  change (8*m)*B ≤ P+(P+1) at hcap
  rw [Nat.mul_assoc] at hcap
  have hma := Nat.mul_le_mul_left m hupper
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm] at hma
  have hPm : 2*m ≤ P := (le_max_right ..).trans hP
  change m*a ≤ P
  omega

end SeedCost

#print axioms SeedCost.base_cost_cutoff
#print axioms SeedCost.prime_count_sparse
#print axioms SeedCost.offseed_cost_cutoff
#print axioms SeedCost.offseed_max_growth

namespace SeedCost

/-- A uniform linear ceiling on the largest off-seed prime defines a finite class. -/
theorem finite_offseed_max_linear (K : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ offseedMax n ≤ K * n.factorization 2}.Finite := by
  obtain ⟨A,hA⟩ := offseed_max_growth (K+1)
  refine ((Set.finite_Iic (A+2)).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k).subset ?_
  intro n hn
  obtain ⟨hu,hp⟩ := hn
  have hbound : n.factorization 2 ≤ A := by
    by_contra! h
    have hh := hA n hu h.le
    change offseedMax n ≤ K * n.factorization 2 at hp
    rw [Nat.add_mul, one_mul] at hh
    omega
  rw [Nat.factorization_def n Nat.prime_two] at hbound
  exact Set.mem_biUnion (x := n.primeFactors.card)
    (Set.mem_Iic.mpr ((OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le hu).trans
      (Nat.add_le_add_right hbound 2))) ⟨hu,rfl⟩

end SeedCost

#print axioms SeedCost.finite_offseed_max_linear

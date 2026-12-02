import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1

/-! Explicit exclusions for the odd exponent of a sole repeated odd prime base 5. -/

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

namespace Erdos1052.RepeatedFive

private theorem odd_shift_dvd (x : ℕ) {k : ℕ} (hk : Odd k) :
    x + 1 ∣ x ^ k + 1 := by
  simpa using hk.nat_add_dvd_pow_add_pow x 1

private theorem component_shift {n x : ℕ} (hn : IsUnitaryPerfect n)
    (hx : x ∈ n.primeFactors) : x ^ n.factorization x + 1 ∣ 2 * n := by
  rw [← prod_eq_two_mul hn, add_comm]
  exact Finset.dvd_prod_of_mem _ hx

/-- Two components congruent to minus one modulo three, both raised
to odd exponents, consume two distinct factors of three. Includes base two. -/
theorem unique_donor {n p r : ℕ} (hn : IsUnitaryPerfect n) (h9 : ¬ 9 ∣ n)
    (hp : p ∈ n.primeFactors) (hr : r ∈ n.primeFactors)
    (hp3 : p % 3 = 2) (hr3 : r % 3 = 2)
    (he : Odd (n.factorization p)) (hf : Odd (n.factorization r)) : p = r := by
  by_contra hne
  let f := fun q => 1 + q ^ n.factorization q
  have three (q : ℕ) (hq : q % 3 = 2) (ho : Odd (n.factorization q)) : 3 ∣ f q :=
    (show 3 ∣ q + 1 by omega).trans (by simpa [f, add_comm] using odd_shift_dvd q ho)
  have hsub : ({p, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> assumption
  have hd := Finset.prod_dvd_prod_of_subset _ _ f hsub
  have hpr : f p * f r ∣ 2 * n := by
    simpa [Finset.prod_insert, hne, f, prod_eq_two_mul hn] using hd
  have h := (Nat.mul_dvd_mul (three p hp3 he) (three r hr3 hf)).trans hpr
  omega


private theorem in_support {n r : ℕ} (hn : IsUnitaryPerfect n) (hr : r.Prime)
    (hr2 : r ≠ 2) (h : r ∣ 2*n) : r ∈ n.primeFactors := by
  exact Nat.mem_primeFactors.mpr ⟨hr, (hr.dvd_mul.mp h).resolve_left
    (fun H => hr2 (((Nat.dvd_prime Nat.prime_two).mp H).resolve_left hr.ne_one)), hn.2.ne'⟩

private theorem seed_dvd {r d : ℕ} (h : (5 : ZMod r)^d + 1 = 0) : r ∣ 5^d+1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow] using h

/-- No listed integer divides the exponent of 5. All other odd primes may be
arbitrarily large, and the binary exponent is unrestricted. -/
set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
theorem excluded_divisors {n : ℕ} (hn : IsUnitaryPerfect n)
    (onlyFive : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (ho : Odd (n.factorization 5)) :
    ∀ d ∈ ([2011, 2053, 2269, 2281, 2293, 2377, 2473, 2551, 2617, 822649, 877969, 982081] : List ℕ),
      ¬ d ∣ n.factorization 5 := by
  have H5 := (onlyFive 5).mpr rfl
  have mem5 : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_five, (show 5 ∣ 5^2 by decide).trans H5.2.2, hn.2.ne'⟩
  have h9 : ¬ 9 ∣ n := fun H => by
    have bad := (onlyFive 3).mp ⟨Nat.prime_three, by decide, H⟩
    omega
  have simple {r : ℕ} (hr : r ∈ n.primeFactors) (r2 : r ≠ 2) (r5 : r ≠ 5) :
      n.factorization r = 1 := by
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra h
    have hd := (pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (show 2 ≤ n.factorization r by omega)
    exact r5 ((onlyFive r).mp ⟨pr, r2, hd⟩)
  have seed {d r : ℕ} (h : d ∣ n.factorization 5) (pr : r.Prime) (r2 : r ≠ 2)
      (hd : r ∣ 5^d+1) : r ∈ n.primeFactors := by
    obtain ⟨j,hj⟩ := h
    have oj := (Nat.odd_mul.mp (hj ▸ ho : Odd (d*j))).2
    have lift : 5^d+1 ∣ 5^n.factorization 5+1 := by
      rw [hj, pow_mul]; exact odd_shift_dvd _ oj
    exact in_support hn pr r2 (hd.trans (lift.trans (component_shift hn mem5)))
  have step {r q : ℕ} (hr : r ∈ n.primeFactors) (r2 : r ≠ 2) (r5 : r ≠ 5)
      (pq : q.Prime) (q2 : q ≠ 2) (hd : q ∣ r+1) : q ∈ n.primeFactors := by
    have H := component_shift hn hr
    rw [simple hr r2 r5, pow_one] at H
    exact in_support hn pq q2 (hd.trans H)
  have bad {r : ℕ} (hr : r ∈ n.primeFactors) (r2 : r ≠ 2) (r5 : r ≠ 5)
      (r3 : r%3=2) : False := by
    have hodd : Odd (n.factorization r) := by rw [simple hr r2 r5]; decide
    exact r5 (unique_donor hn h9 hr mem5 r3 (by decide) hodd ho)
  have badFactor {w : ℕ} (hw : w ∣ 2*n) (h2 : ¬ 2 ∣ w) (h5 : ¬ 5 ∣ w)
      (h3 : w%3=2) : False := by
    obtain ⟨r,pr,rd,r3⟩ := exists_prime_mod3 w h3
    have r2 : r ≠ 2 := fun eq => h2 (eq ▸ rd)
    have r5 : r ≠ 5 := fun eq => h5 (eq ▸ rd)
    exact bad (in_support hn pr r2 (rd.trans hw)) r2 r5 r3
  intro d hd hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have modHit := seed_dvd (r := 241321) (d := 2011) (by reduce_mod_char)
    have p0 := seed hit (by decide +kernel : Nat.Prime 241321) (by decide) modHit
    have p1 := step p0 (by decide) (by decide) (by decide +kernel : Nat.Prime 120661) (by decide) (by decide)
    have p2 := step p1 (by decide) (by decide) (by decide +kernel : Nat.Prime 60331) (by decide) (by decide)
    have p3 := step p2 (by decide) (by decide) (by decide +kernel : Nat.Prime 15083) (by decide) (by decide)
    exact bad p3 (by decide) (by decide) (by decide)
  · have modHit := seed_dvd (r := 5382967) (d := 2053) (by reduce_mod_char)
    have p0 := seed hit (by decide +kernel : Nat.Prime 5382967) (by decide) modHit
    have p1 := step p0 (by decide) (by decide) (by decide +kernel : Nat.Prime 672871) (by decide) (by decide)
    have p2 := step p1 (by decide) (by decide) (by decide +kernel : Nat.Prime 241) (by decide) (by decide)
    have p3 := step p2 (by decide) (by decide) (by decide +kernel : Nat.Prime 11) (by decide) (by decide)
    exact bad p3 (by decide) (by decide) (by decide)
  · have modHit := seed_dvd (r := 122527) (d := 2269) (by reduce_mod_char)
    have p0 := seed hit (by decide +kernel : Nat.Prime 122527) (by decide) modHit
    have p1 := step p0 (by decide) (by decide) (by decide +kernel : Nat.Prime 547) (by decide) (by decide)
    have p2 := step p1 (by decide) (by decide) (by decide +kernel : Nat.Prime 137) (by decide) (by decide)
    exact bad p2 (by decide) (by decide) (by decide)
  · have modHit := seed_dvd (r := 2600341) (d := 2281) (by reduce_mod_char)
    have p0 := seed hit (by decide +kernel : Nat.Prime 2600341) (by decide) modHit
    have p1 := step p0 (by decide) (by decide) (by decide +kernel : Nat.Prime 41941) (by decide) (by decide)
    have p2 := step p1 (by decide) (by decide) (by decide +kernel : Nat.Prime 67) (by decide) (by decide)
    have p3 := step p2 (by decide) (by decide) (by decide +kernel : Nat.Prime 17) (by decide) (by decide)
    exact bad p3 (by decide) (by decide) (by decide)
  · have modHit := seed_dvd (r := 687901) (d := 2293) (by reduce_mod_char)
    have p0 := seed hit (by decide +kernel : Nat.Prime 687901) (by decide) modHit
    have p1 := step p0 (by decide) (by decide) (by decide +kernel : Nat.Prime 343951) (by decide) (by decide)
    have p2 := step p1 (by decide) (by decide) (by decide +kernel : Nat.Prime 83) (by decide) (by decide)
    exact bad p2 (by decide) (by decide) (by decide)
  · have modHit := seed_dvd (r := 1155223) (d := 2377) (by reduce_mod_char)
    have p0 := seed hit (by decide +kernel : Nat.Prime 1155223) (by decide) modHit
    have p1 := step p0 (by decide) (by decide) (by decide +kernel : Nat.Prime 421) (by decide) (by decide)
    have p2 := step p1 (by decide) (by decide) (by decide +kernel : Nat.Prime 211) (by decide) (by decide)
    have p3 := step p2 (by decide) (by decide) (by decide +kernel : Nat.Prime 53) (by decide) (by decide)
    exact bad p3 (by decide) (by decide) (by decide)
  · have modHit := seed_dvd (r := 10386601) (d := 2473) (by reduce_mod_char)
    have p0 := seed hit (by decide +kernel : Nat.Prime 10386601) (by decide) modHit
    have p1 := step p0 (by decide) (by decide) (by decide +kernel : Nat.Prime 5193301) (by decide) (by decide)
    have p2 := step p1 (by decide) (by decide) (by decide +kernel : Nat.Prime 32869) (by decide) (by decide)
    have p3 := step p2 (by decide) (by decide) (by decide +kernel : Nat.Prime 173) (by decide) (by decide)
    exact bad p3 (by decide) (by decide) (by decide)
  · have modHit := seed_dvd (r := 459181) (d := 2551) (by reduce_mod_char)
    have p0 := seed hit (by decide +kernel : Nat.Prime 459181) (by decide) modHit
    have p1 := step p0 (by decide) (by decide) (by decide +kernel : Nat.Prime 229591) (by decide) (by decide)
    have p2 := step p1 (by decide) (by decide) (by decide +kernel : Nat.Prime 11) (by decide) (by decide)
    exact bad p2 (by decide) (by decide) (by decide)
  · have modHit := seed_dvd (r := 2351688541) (d := 2617) (by reduce_mod_char)
    have p0 := seed hit (by decide +kernel : Nat.Prime 2351688541) (by decide) modHit
    have p1 := step p0 (by decide) (by decide) (by decide +kernel : Nat.Prime 167977753) (by decide) (by decide)
    have p2 := step p1 (by decide) (by decide) (by decide +kernel : Nat.Prime 76423) (by decide) (by decide)
    have p3 := step p2 (by decide) (by decide) (by decide +kernel : Nat.Prime 41) (by decide) (by decide)
    exact bad p3 (by decide) (by decide) (by decide)
  · have modHit := seed_dvd (r := 27970067) (d := 822649) (by reduce_mod_char)
    obtain ⟨j,hj⟩ := hit
    have oj := (Nat.odd_mul.mp (hj ▸ ho : Odd (822649*j))).2
    have lift : 5^822649+1 ∣ 5^n.factorization 5+1 := by
      rw [hj,pow_mul]; exact odd_shift_dvd _ oj
    exact badFactor (modHit.trans (lift.trans (component_shift hn mem5))) (by decide) (by decide) (by decide)
  · have modHit := seed_dvd (r := 566846637347) (d := 877969) (by reduce_mod_char)
    obtain ⟨j,hj⟩ := hit
    have oj := (Nat.odd_mul.mp (hj ▸ ho : Odd (877969*j))).2
    have lift : 5^877969+1 ∣ 5^n.factorization 5+1 := by
      rw [hj,pow_mul]; exact odd_shift_dvd _ oj
    exact badFactor (modHit.trans (lift.trans (component_shift hn mem5))) (by decide) (by decide) (by decide)
  · have modHit := seed_dvd (r := 100172263) (d := 982081) (by reduce_mod_char)
    have p0 := seed hit (by decide +kernel : Nat.Prime 100172263) (by decide) modHit
    have p1 := step p0 (by decide) (by decide) (by decide +kernel : Nat.Prime 29) (by decide) (by decide)
    exact bad p1 (by decide) (by decide) (by decide)

end Erdos1052.RepeatedFive

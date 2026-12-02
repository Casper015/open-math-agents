import Mathlib

/-!
# A conditional upper bound for the exponent of 2 in Erdős problem 1052

For a >= 10 and h > 0, write F = 2^a + 1. If a divisor D of F has D^2 >= F
and every prime divisor of D divides 2^(2h)-1, then a divides h.  In
particular a <= h.  The prime factors of D are counted with multiplicity
in D^2. The fixed-period assumption need not hold for other factors of F.

The cutoff cannot be decreased to 9: a=9, h=1, D=27 gives a counterexample.
No assertion here shows that a common h exists for all unitary perfect
numbers. The two lemmas and the implication are valid for arbitrary seeds.
-/

namespace UnitaryForest

theorem seedSupport_parity {a h D : ℕ} (ha : 0 < a) (hh : 0 < h)
    (hD : D ∣ 2 ^ a + 1)
    (hs : ∀ p : ℕ, p.Prime → p ∣ D → p ∣ 2 ^ (2 * h) - 1) :
    let d := a.gcd h
    let k := a / d
    (Even k → D = 1) ∧ (Odd k → D ∣ (2 ^ d + 1) * k) := by
  let d := a.gcd h
  let k := a / d
  change (Even k → D = 1) ∧ (Odd k → D ∣ (2 ^ d + 1) * k)
  have hda : d ∣ a := Nat.gcd_dvd_left a h
  have hd : 0 < d := Nat.gcd_pos_of_pos_right a hh
  have hdk : d * k = a := Nat.mul_div_cancel' hda
  have hk : 0 < k := Nat.div_pos (Nat.le_of_dvd ha hda) hd
  have hD0 : D ≠ 0 := by rintro rfl; simp at hD
  have hFodd : ¬ 2 ∣ 2 ^ a + 1 := by
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    simp [pow_succ]
  have diff (u : ℕ) : 2 ^ (2 * u) - 1 = (2 ^ u + 1) * (2 ^ u - 1) := by
    rw [Nat.mul_comm 2 u, pow_mul]
    simpa using Nat.pow_two_sub_pow_two (2 ^ u) 1
  have local_data (p : ℕ) (hp : p.Prime) (hpD : p ∣ D) :
      Odd p ∧ (p ∣ 2 ^ (2 * d) - 1) ∧ (¬ p ∣ 2 ^ a - 1) ∧ (p ∣ 2 ^ d + 1) := by
    have hpF := hpD.trans hD
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact hFodd hpF
    have hnot : ¬ p ∣ 2 ^ a - 1 := by
      intro hm
      have ht : p ∣ 2 := by
        have ht := Nat.dvd_sub hpF hm
        rwa [show 2 ^ a + 1 - (2 ^ a - 1) = 2 by have := Nat.one_le_two_pow (n := a); omega] at ht
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ht)
    have hpa : p ∣ 2 ^ (2 * a) - 1 := by
      rw [diff]
      exact hpF.trans (dvd_mul_right ..)
    have hcommon := Nat.dvd_gcd hpa (hs p hp hpD)
    rw [Nat.pow_sub_one_gcd_pow_sub_one, Nat.gcd_mul_left] at hcommon
    have hsquare : p ∣ 2 ^ (2 * d) - 1 := hcommon
    obtain hplus | hminus := hp.dvd_mul.mp ((diff d) ▸ hsquare)
    · exact ⟨hp.odd_of_ne_two hp2, hsquare, hnot, hplus⟩
    · exact False.elim (hnot (hminus.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hda)))
  constructor
  · intro he
    by_contra hn
    obtain ⟨p, hp, hpD⟩ := Nat.exists_prime_and_dvd hn
    obtain ⟨_, hsquare, hnot, _⟩ := local_data p hp hpD
    have hdiv : 2 * d ∣ a := by
      obtain ⟨t, ht⟩ := he.two_dvd
      exact ⟨t, by calc
        a = d * k := hdk.symm
        _ = (2 * d) * t := by rw [ht]; ring⟩
    exact hnot (hsquare.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hdiv))
  · intro ho
    apply (Nat.factorization_le_iff_dvd hD0 (mul_ne_zero (by positivity) hk.ne')).mp
    intro p
    by_cases hp : p.Prime
    · by_cases hpD : p ∣ D
      · have : Fact p.Prime := ⟨hp⟩
        obtain ⟨hpodd, _, _, hplus⟩ := local_data p hp hpD
        have hpx : ¬ p ∣ 2 ^ d := by
          intro hx
          exact hp.not_dvd_one (by
            have := Nat.dvd_sub hplus hx
            simpa using this)
        have hle := ((Nat.factorization_le_iff_dvd hD0 (by positivity)).mpr hD) p
        simp only [Nat.factorization_def _ hp] at hle ⊢
        rw [padicValNat.mul (by positivity) hk.ne']
        apply hle.trans_eq
        rw [← hdk, pow_mul]
        simpa using padicValNat.pow_add_pow hpodd hplus hpx ho
      · simp [Nat.factorization_eq_zero_of_not_dvd hpD]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end UnitaryForest

namespace SeedUpperBound


/-- Squaring a linear term costs at most a factor two when k is incremented. -/
private theorem grow_k {x k : ℕ} (hx : 2 ≤ x) (hk : 3 ≤ k)
    (h : (k*(x+1))^2 ≤ x^k) : ((k+1)*(x+1))^2 ≤ x^(k+1) := by
  have step : (k+1)^2 ≤ 2*k^2 := by nlinarith [Nat.mul_le_mul_left k hk]
  calc
    ((k+1)*(x+1))^2 = (k+1)^2*(x+1)^2 := mul_pow .. 
    _ ≤ (2*k^2)*(x+1)^2 := Nat.mul_le_mul_right _ step
    _ = 2*(k*(x+1))^2 := by ring
    _ ≤ 2*x^k := Nat.mul_le_mul_left _ h
    _ ≤ x^(k+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hx

private theorem grow_d {d k : ℕ} (hk : 2 ≤ k)
    (h : (k*(2^d+1))^2 ≤ (2^d)^k) :
    (k*(2^(d+1)+1))^2 ≤ (2^(d+1))^k := by
  have h4 : 4 ≤ (2:ℕ)^k := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  rw [pow_succ (2:ℕ) d, mul_pow (2^d) 2 k]
  calc
    (k*(2^d*2+1))^2 ≤ (2*(k*(2^d+1)))^2 := by
      apply Nat.pow_le_pow_left
      nlinarith
    _ = (k*(2^d+1))^2 * 4 := by ring
    _ ≤ (2^d)^k*2^k := Nat.mul_le_mul h h4

private theorem rectangle {d₀ k₀ d k : ℕ} (hd₀ : 1 ≤ d₀) (hk₀ : 3 ≤ k₀)
    (start : (k₀*(2^d₀+1))^2 ≤ (2^d₀)^k₀) (hd : d₀ ≤ d) (hk : k₀ ≤ k) :
    (k*(2^d+1))^2 ≤ (2^d)^k := by
  have hdBase : (k₀*(2^d+1))^2 ≤ (2^d)^k₀ := by
    induction d,hd using Nat.le_induction with
    | base => exact start
    | succ d hd ih => exact grow_d (by omega) ih
  have hx : 2 ≤ (2:ℕ)^d := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ d by omega))
  induction k,hk using Nat.le_induction with
  | base => exact hdBase
  | succ k hk ih => exact grow_k hx (by omega) ih

/-- With a=d*k >= 10 and k odd and greater than one, the inherited
prime-power budget (2^d+1)*k has square less than 2^a+1. -/
theorem inherited_budget {d k : ℕ} (hd : 0 < d) (hk : 1 < k) (hodd : Odd k)
    (ha : 10 ≤ d*k) : ((2^d+1)*k)^2 < 2^(d*k)+1 := by
  rw [mul_comm (2^d+1) k, pow_mul]
  apply Nat.lt_succ_of_le
  obtain ⟨t,ht⟩ := hodd
  by_cases hlarge : 4 ≤ d
  · exact rectangle (d₀:=4) (k₀:=3) (by decide) (by decide) (by decide) hlarge (by omega)
  by_cases hmid : 2 ≤ d
  · have hfive : 5 ≤ k := by
      by_contra! h
      have he : k=3 := by omega
      rw [he] at ha
      omega
    exact rectangle (d₀:=2) (k₀:=5) (by decide) (by decide) (by decide) hmid hfive
  · have he : d=1 := by omega
    subst d
    simp only [one_mul] at ha
    exact rectangle (d₀:=1) (k₀:=11) (by decide) (by decide) (by decide) (by decide) (by omega)


/-- If at least half of the logarithmic size of the seed is carried by primes
with order dividing 2h, then a divides h, for a >= 10. -/
theorem exponent_dvd_period {a h D : ℕ} (ha : 10 ≤ a) (hh : 0 < h)
    (hD : D ∣ 2^a+1)
    (hs : ∀ p : ℕ, p.Prime → p ∣ D → p ∣ 2^(2*h)-1)
    (hbig : 2^a+1 ≤ D^2) : a ∣ h := by
  let d := a.gcd h
  let k := a / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_right a hh
  have hda : d ∣ a := Nat.gcd_dvd_left a h
  have hdk : d*k = a := Nat.mul_div_cancel' hda
  have hk : 0 < k := Nat.div_pos (Nat.le_of_dvd (by omega) hda) hd
  have hpar := UnitaryForest.seedSupport_parity (by omega : 0<a) hh hD hs
  change (Even k → D=1) ∧ (Odd k → D ∣ (2^d+1)*k) at hpar
  by_cases one : k=1
  · have e : d=a := by simpa [one] using hdk
    exact e ▸ Nat.gcd_dvd_right a h
  · rcases Nat.even_or_odd k with hev | hod
    · rw [hpar.1 hev] at hbig
      have hp : 0 < (2:ℕ)^a := by positivity
      simp at hbig
    · have bound := Nat.le_of_dvd (show 0 < (2^d+1)*k by positivity) (hpar.2 hod)
      have grow := inherited_budget hd (by omega : 1<k) hod (hdk.symm ▸ ha)
      rw [hdk] at grow
      exact False.elim ((not_lt_of_ge hbig) ((Nat.pow_le_pow_left bound 2).trans_lt grow))
end SeedUpperBound
#print axioms SeedUpperBound.exponent_dvd_period

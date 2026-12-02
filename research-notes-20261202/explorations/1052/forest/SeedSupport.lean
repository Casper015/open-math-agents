import Mathlib

/-! # The part of a binary seed supported on the primes of a fixed period -/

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

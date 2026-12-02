import Mathlib

namespace ThreeFree

/-- Choose one exponent beyond any threshold so no tested odd prime divides
    b^e + 1, simultaneously for every base b. -/
theorem uniform_odd_prime_avoidance (K M : ℕ) :
    ∃ e : ℕ, M < e ∧ Even e ∧
      ∀ b q : ℕ, q.Prime → 2 < q → q ≤ K → ¬ q ∣ b ^ e + 1 := by
  let e := K.factorial * ((M + 1) * 2)
  have hfac : 0 < K.factorial := Nat.factorial_pos _
  have he : M < e := by
    dsimp [e]
    calc
      M < (M + 1) * 2 := by omega
      _ ≤ K.factorial * ((M + 1) * 2) := Nat.le_mul_of_pos_left _ hfac
  refine ⟨e, he, ⟨K.factorial * (M + 1), by dsimp [e]; ring⟩, ?_⟩
  intro b q hq hgt hK
  have hd : q.totient ∣ e := by
    exact (Nat.dvd_factorial (Nat.totient_pos.mpr hq.pos) ((Nat.totient_le q).trans hK)).trans
      (dvd_mul_right K.factorial ((M + 1) * 2))
  rcases Nat.coprime_or_dvd_of_prime hq b with cop | div
  · obtain ⟨t, ht⟩ := hd
    have hpow : b ^ e ≡ 1 [MOD q] := by
      rw [ht, pow_mul]
      simpa using (Nat.ModEq.pow_totient cop.symm).pow t
    have hplus : b ^ e + 1 ≡ 2 [MOD q] := hpow.add_right 1
    intro bad
    have contra := hplus.symm.trans (Nat.modEq_zero_iff_dvd.mpr bad)
    have small := Nat.le_of_dvd (by decide : 0 < 2) (Nat.modEq_zero_iff_dvd.mp contra)
    omega
  · have hpow : q ∣ b ^ e := dvd_pow div (by omega)
    have hplus : b ^ e + 1 ≡ 1 [MOD q] :=
      (Nat.modEq_zero_iff_dvd.mpr hpow).add_right 1
    intro bad
    have contra := hplus.symm.trans (Nat.modEq_zero_iff_dvd.mpr bad)
    have small := Nat.le_of_dvd (by decide : 0 < 1) (Nat.modEq_zero_iff_dvd.mp contra)
    omega

end ThreeFree

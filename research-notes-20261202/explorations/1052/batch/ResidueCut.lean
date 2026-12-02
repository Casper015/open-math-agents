import Mathlib

namespace ThreeFree

/-- Neither the binary seed with even exponent nor any even-exponent output
    can feed a prime that is three modulo four. -/
theorem no_even_power_feed {b e q : ℕ} (hq : q.Prime) (hq3 : q % 4 = 3)
    (he : Even e) : ¬ q ∣ b ^ e + 1 := by
  letI : Fact q.Prime := ⟨hq⟩
  obtain ⟨t, rfl⟩ := he
  intro hd
  have h := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at h
  rw [pow_add] at h
  have hs : ((b : ZMod q) ^ t) ^ 2 = -1 := by
    rw [pow_two]
    exact eq_neg_of_add_eq_zero_left h
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one hs hq3

/-- Any nonempty class of prime powers that is supplied by its own halved
    outputs and an external factor must have some base dividing the external
    factor. For the 3 mod 4 cut, even-exponent sources can be discarded. -/
theorem cut_needs_external_prime (S : Finset ℕ) (e : ℕ → ℕ) (outside : ℕ)
    (hne : S.Nonempty) (hp : ∀ p ∈ S, p.Prime)
    (he : ∀ p ∈ S, 0 < e p)
    (h : (∏ p ∈ S, p ^ e p) ∣ outside * ∏ p ∈ S, (p ^ e p + 1) / 2) :
    ∃ p ∈ S, p ∣ outside := by
  by_contra hn
  push_neg at hn
  have cop : (∏ p ∈ S, p ^ e p).Coprime outside := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hm
    exact ((hp p hm).coprime_iff_not_dvd.mpr (hn p hm)).pow_left _
  have big (p : ℕ) (hm : p ∈ S) : 1 < p ^ e p :=
    one_lt_pow₀ (hp p hm).one_lt (Nat.ne_of_gt (he p hm))
  have pos (p : ℕ) (hm : p ∈ S) : 0 < (p ^ e p + 1) / 2 := by
    have := big p hm
    omega
  have smaller (p : ℕ) (hm : p ∈ S) : (p ^ e p + 1) / 2 < p ^ e p := by
    have := big p hm
    omega
  have strict := Finset.prod_lt_prod_of_nonempty pos smaller hne
  exact (not_le_of_gt strict) (Nat.le_of_dvd (Finset.prod_pos pos) (cop.dvd_of_dvd_mul_left h))

end ThreeFree

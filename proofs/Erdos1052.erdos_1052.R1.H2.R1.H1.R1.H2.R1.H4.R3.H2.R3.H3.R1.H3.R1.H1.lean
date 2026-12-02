import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H3_R1
/-! In the branch with repeated odd prime 17 and simple divisor 139, the
successor 140 consumes both 5 and 7. Likewise 6 consumes 3. This restricts
the possible prime divisors of all other successors. We first certify a
finite list below 100000. We prune it using closure, uniqueness of suppliers
and squarefreeness away from 2 and 17. Disjoint decreasing chains bound the
product over every prime above the cutoff, without any bound on n.

The chain and smooth-tail argument below adapts the 11-adic estimate of
Erdos1052 R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R3 to 17. The multiplier
closure criterion is from its descendant R3.H1.R1.H2.R1. The prime lists,
five forced divisors and rational certificates here concern the 139 branch. -/

namespace OMA.PrimeSupport139
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem telescope (t : ℚ) (ht : 5 < t) (F : ℕ → ℚ) (h0 : ∀ j, 0 ≤ F j)
    (hF : ∀ j, F j ≤ (t*17^j)/(t*17^j-4)) (k : ℕ) :
    ∏ j ∈ Finset.range k, F j ≤ t/(t-5) := by
  have hgt (j : ℕ) : 5 < t*17^j := by
    have hpow : (1:ℚ) ≤ 17^j := one_le_pow₀ (by norm_num)
    calc 5 < t := ht
         _ ≤ t*17^j := le_mul_of_one_le_right (by linarith) hpow
  have bound (n : ℕ) : (∏ j ∈ Finset.range n, F j) * (t*17^n/(t*17^n-5)) ≤ t/(t-5) := by
    induction n with
    | zero => simp
    | succ n ih =>
      let x := t*(17:ℚ)^n
      have hx : 5 < x := hgt n
      have h17 : t*17^(n+1) = 17*x := by dsimp [x]; ring
      have hstep : x/(x-4) * ((17*x)/(17*x-5)) ≤ x/(x-5) := by
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
        nlinarith
      rw [Finset.prod_range_succ, h17, mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun j _ => h0 j)) ih
      exact (mul_le_mul_of_nonneg_right (hF n) (div_nonneg (by linarith) (by linarith))).trans hstep
  have hone : 1 ≤ t*17^k/(t*17^k-5) := by
    rw [le_div_iff₀ (by linarith [hgt k])]
    linarith
  exact (le_mul_of_one_le_right (Finset.prod_nonneg fun j _ => h0 j) hone).trans (bound k)

private theorem smooth_tail (Q : Finset ℕ) (N J : ℕ) (hN : 5 ≤ N) (hJ : 5 < 17^J)
    (hge : ∀ q ∈ Q, N ≤ q)
    (hsm : ∀ q ∈ Q, ∃ i j : ℕ, q+1=2^i*17^j) :
    ∏ q ∈ Q, ((q:ℚ)+1)/((q:ℚ)-1) ≤
    (((N:ℚ)+1)/((N:ℚ)-3))^J * ((17:ℚ)^J/(17^J-5)) := by
  classical
  have hw : ∀ q : ℕ, ∃ i j : ℕ, q ∈ Q → q+1=2^i*17^j := by
    intro q
    by_cases h : q ∈ Q
    · obtain ⟨i,j,eq⟩ := hsm q h
      exact ⟨i,j,fun _ => eq⟩
    · exact ⟨0,0,fun hm => (h hm).elim⟩
  choose I V hIV using hw
  let F := fun j : ℕ => ∏ q ∈ Q.filter (fun q => V q=j), ((q:ℚ)+1)/((q:ℚ)-1)
  have h0 (j : ℕ) : 0 ≤ F j := by
    apply Finset.prod_nonneg
    intro q hq
    apply B_nonneg
    have := hge q (Finset.mem_filter.mp hq).1
    omega
  have fiber (j a : ℕ) (ha : 4 ≤ a)
      (hqa : ∀ q ∈ Q.filter (fun q => V q=j), a ≤ q) :
      F j ≤ ((a:ℚ)+1)/((a:ℚ)-3) := by
    apply tail_bound _ _ _ rfl ha hqa
    intro q hq r hr hqr
    obtain ⟨hqQ,hqj⟩ := Finset.mem_filter.mp hq
    obtain ⟨hrQ,hrj⟩ := Finset.mem_filter.mp hr
    have eq := hIV q hqQ
    have er := hIV r hrQ
    rw [hqj] at eq
    rw [hrj] at er
    have hle : I q < I r := by
      by_contra! h
      have h' := Nat.mul_le_mul_right (17^j) (Nat.pow_le_pow_right (by decide : 0 < 2) h)
      omega
    have h' := Nat.mul_le_mul_right (17^j) (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hle))
    rw [pow_succ] at h'
    nlinarith only [eq, er, h']
  have hhigh (k : ℕ) : F (J+k) ≤ ((17:ℚ)^J*17^k)/((17:ℚ)^J*17^k-4) := by
    have hbig : 5 < (17:ℕ)^(J+k) := lt_of_lt_of_le hJ (Nat.pow_le_pow_right (by decide) (by omega))
    have H := fiber (J+k) (17^(J+k)-1) (by omega) (by
      intro q hq
      obtain ⟨hqQ,hqj⟩ := Finset.mem_filter.mp hq
      have eq := hIV q hqQ
      rw [hqj] at eq
      have hmul : 17^(J+k) ≤ 2^(I q)*17^(J+k) := by
        exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
      omega)
    rw [Nat.cast_sub (by omega : 1 ≤ (17:ℕ)^(J+k))] at H
    push_cast at H
    rw [← pow_add]
    convert H using 1; ring
  let K := Q.sup V+1
  have hmap : ∀ q ∈ Q, V q ∈ Finset.range (J+K) := by
    intro q hq
    apply Finset.mem_range.mpr
    have := Finset.le_sup (f:=V) hq
    dsimp [K]; omega
  have eq := Finset.prod_fiberwise_of_maps_to hmap (fun q : ℕ => ((q:ℚ)+1)/((q:ℚ)-1))
  change ∏ j ∈ Finset.range (J+K), F j = _ at eq
  rw [← eq, Finset.prod_range_add]
  have low : ∏ j ∈ Finset.range J, F j ≤ (((N:ℚ)+1)/((N:ℚ)-3))^J := by
    rw [← Finset.card_range J, ← Finset.prod_const]
    simpa using Finset.prod_le_prod (s:=Finset.range J) (fun j _ => h0 j)
      (fun j _ => fiber j N (by omega) (fun q hq => hge q (Finset.mem_filter.mp hq).1))
  have hi := telescope ((17:ℚ)^J) (by exact_mod_cast hJ) (fun k => F (J+k)) (fun k => h0 _) hhigh K
  have hNq : (5:ℚ) ≤ N := by exact_mod_cast hN
  exact mul_le_mul low hi (Finset.prod_nonneg fun k _ => h0 _)
    (pow_nonneg (div_nonneg (by positivity) (by linarith)) _)

private theorem balance_q {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+17^e)*∏ p ∈ P,(p+1) = 2^(m+1)*17^e*∏ p ∈ P,p) :
    (1 + 1 / (2 : ℚ) ^ m) * (1+1/(17:ℚ)^e) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * (1+17^e) * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 17^e * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linear_combination hcast


private theorem upper_tail {P : Finset ℕ} {X : List ℕ} {N J : ℕ} (hN5 : 5 ≤ N) (hJ : 5 < 17^J)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P)
    (s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p')
    (hcl : ∀ p ∈ P, p < N → p ∈ X) :
    ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1/(p:ℚ)) ≤
    (((N : ℚ)+1) / ((N:ℚ)-1)) ^ X.length * ((((N:ℚ)+1)/((N:ℚ)-3))^J * ((17:ℚ)^J/(17^J-5))) := by
  classical
  obtain ⟨g, hg⟩ := exists_child ({17} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({17} : Finset ℕ) → c ≠ 17 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 17 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (hP p hp).1 (hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    exact hcX
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ X.length := by
    refine (Finset.card_le_card_of_injOn g (t := X.toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)

  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)

  have hsmooth := smooth_tail (R.filter (fun q => ¬ g q ≠ 1)) N J hN5 hJ
    (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp hq).1))
    (fun q hq => two_pow_mul_pow_of_odd_primes_eq (by omega)
      (fun c hc hc2 hd => Finset.mem_singleton.mp ((hg q).2.1 (not_not.mp (Finset.mem_filter.mp hq).2) c hc hc2 hd)))
  apply hpath.trans
  rw [← Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)]
  exact mul_le_mul (hprodA.trans (pow_le_pow_right₀ hBN1 hcardA)) hsmooth
    (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
    (pow_nonneg (zero_le_one.trans hBN1) _)


private theorem cover (primes values : List ℕ) (limit : ℕ) (one : 1 ∈ values)
    (closed : (primes.all fun p => values.all fun j =>
      decide (limit ≤ j*p) || values.contains (j*p)) = true)
    (k : ℕ) (hk : 0 < k) (hlimit : k < limit)
    (allowed : ∀ p, p.Prime → p ∣ k → p ∈ primes) : k ∈ values := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h1 : k = 1
    · simpa [h1] using one
    have pf := Nat.minFac_prime h1
    have dvd := Nat.minFac_dvd k
    obtain ⟨j, hj⟩ := dvd
    have jk : j < k := by
      have := pf.two_le
      have jp : 0 < j := by by_contra! h; simp [show j=0 by omega] at hj; omega
      nlinarith
    have jpos : 0 < j := by by_contra! h; simp [show j=0 by omega] at hj; omega
    have jdv : j ∣ k := ⟨k.minFac,by simpa [mul_comm] using hj⟩
    have jmem := ih j jk jpos (by omega) (fun p pp d => allowed p pp (d.trans jdv))
    have pmem := allowed _ pf (Nat.minFac_dvd k)
    have hit := List.all_eq_true.mp (List.all_eq_true.mp closed _ pmem) _ jmem
    simp only [Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem] at hit
    have kp : j*k.minFac = k := by simpa [mul_comm] using hj.symm
    rw [kp] at hit
    exact hit.resolve_left (by omega)



private def universe139 : List ℕ :=
  [3, 5, 7, 31, 61, 67, 127, 139, 271, 277, 487, 541, 577, 991, 1087, 1153, 1951, 2143, 2311, 3967,
    4153, 4327, 4447, 4621, 7687, 7873, 7927, 7933, 8191, 8431, 8863, 8893, 9241, 15373, 15493, 15583,
    15607, 16381, 17791, 18223, 18427, 18481, 31231, 32257, 33223, 34303, 34471, 34543, 34687, 35257,
    35911, 36313, 36787, 37117, 59581, 61441, 62983, 63463, 63487, 64513, 65257, 66463, 67447, 68071,
    69247, 70393, 71143, 71167, 71671, 71821, 72493, 73951, 75337, 77317, 78607, 80341]

private def multipliers : List ℕ :=
  [2, 17, 31, 61, 67, 127, 139, 271, 277, 487, 541, 577, 991, 1087, 1153, 1951, 2143, 2311, 3967,
    4153, 4327, 4447, 4621, 7687, 7873, 7927, 7933, 8191, 8431, 8863, 8893, 9241, 15373, 15493, 15583,
    15607, 16381, 17791, 18223, 18427, 18481, 31231, 32257, 33223, 34303, 34471, 34543, 34687, 35257,
    35911, 36313, 36787, 37117, 59581, 61441, 62983, 63463, 63487, 64513, 65257, 66463, 67447, 68071,
    69247, 70393, 71143, 71167, 71671, 71821, 72493, 73951, 75337, 77317, 78607, 80341]

private def smoothValues : List ℕ :=
  [1, 2, 4, 8, 16, 17, 31, 32, 34, 61, 62, 64, 67, 68, 122, 124, 127, 128, 134, 136, 139, 244, 248,
    254, 256, 268, 271, 272, 277, 278, 289, 487, 488, 496, 508, 512, 527, 536, 541, 542, 544, 554, 556,
    577, 578, 961, 974, 976, 991, 992, 1016, 1024, 1037, 1054, 1072, 1082, 1084, 1087, 1088, 1108,
    1112, 1139, 1153, 1154, 1156, 1891, 1922, 1948, 1951, 1952, 1982, 1984, 2032, 2048, 2074, 2077,
    2108, 2143, 2144, 2159, 2164, 2168, 2174, 2176, 2216, 2224, 2278, 2306, 2308, 2311, 2312, 2363,
    3721, 3782, 3844, 3896, 3902, 3904, 3937, 3964, 3967, 3968, 4064, 4087, 4096, 4148, 4153, 4154,
    4216, 4286, 4288, 4309, 4318, 4327, 4328, 4336, 4348, 4352, 4432, 4447, 4448, 4489, 4556, 4607,
    4612, 4616, 4621, 4622, 4624, 4709, 4726, 4913, 7442, 7564, 7687, 7688, 7747, 7792, 7804, 7808,
    7873, 7874, 7927, 7928, 7933, 7934, 7936, 8128, 8174, 8191, 8192, 8279, 8296, 8306, 8308, 8401,
    8431, 8432, 8479, 8509, 8572, 8576, 8587, 8618, 8636, 8654, 8656, 8672, 8696, 8704, 8863, 8864,
    8893, 8894, 8896, 8959, 8978, 9112, 9197, 9214, 9224, 9232, 9241, 9242, 9244, 9248, 9313, 9418,
    9452, 9809, 9826, 14884, 15097, 15128, 15373, 15374, 15376, 15493, 15494, 15583, 15584, 15607,
    15608, 15616, 15746, 15748, 15854, 15856, 15866, 15868, 15872, 16129, 16256, 16337, 16348, 16381,
    16382, 16384, 16531, 16558, 16592, 16612, 16616, 16771, 16802, 16847, 16862, 16864, 16897, 16958,
    17018, 17144, 17152, 17174, 17236, 17272, 17308, 17312, 17344, 17392, 17408, 17629, 17653, 17726,
    17728, 17786, 17788, 17791, 17792, 17887, 17918, 17956, 18157, 18223, 18224, 18394, 18427, 18428,
    18448, 18464, 18479, 18481, 18482, 18484, 18488, 18496, 18559, 18626, 18836, 18904, 19321, 19363,
    19601, 19618, 19652, 29707, 29768, 29791, 30194, 30256, 30721, 30746, 30748, 30752, 30986, 30988,
    31166, 31168, 31214, 31216, 31231, 31232, 31492, 31496, 31708, 31712, 31732, 31736, 31744, 32147,
    32257, 32258, 32512, 32629, 32674, 32696, 32762, 32764, 32768, 33001, 33062, 33116, 33167, 33184,
    33223, 33224, 33232, 33542, 33604, 33694, 33697, 33724, 33728, 33794, 33916, 34036, 34288, 34303,
    34304, 34348, 34417, 34471, 34472, 34543, 34544, 34616, 34624, 34687, 34688, 34784, 34816, 35179,
    35197, 35257, 35258, 35306, 35309, 35452, 35456, 35572, 35576, 35582, 35584, 35743, 35774, 35836,
    35911, 35912, 36247, 36313, 36314, 36431, 36446, 36448, 36703, 36787, 36788, 36854, 36856, 36896,
    36928, 36958, 36962, 36964, 36968, 36976, 36992, 37117, 37118, 37252, 37669, 37672, 37808, 38503,
    38642, 38659, 38726, 39202, 39236, 39287, 39304, 40171, 58621, 59414, 59536, 59581, 59582, 60388,
    60451, 60481, 60512, 61441, 61442, 61492, 61496, 61504, 61849, 61972, 61976, 62332, 62336, 62428,
    62432, 62462, 62464, 62983, 62984, 62992, 63257, 63416, 63424, 63463, 63464, 63472, 63487, 63488,
    64294, 64387, 64513, 64514, 64516, 65024, 65257, 65258, 65348, 65392, 65524, 65528, 65536, 66002,
    66124, 66232, 66307, 66334, 66368, 66397, 66433, 66446, 66448, 66463, 66464, 66929, 67084, 67208,
    67388, 67394, 67439, 67447, 67448, 67456, 67588, 67693, 67832, 68071, 68072, 68576, 68606, 68608,
    68696, 68707, 68834, 68942, 68944, 69086, 69088, 69232, 69247, 69248, 69374, 69376, 69479, 69568,
    69632, 70333, 70358, 70393, 70394, 70514, 70516, 70601, 70612, 70618, 70904, 70912, 71143, 71144,
    71152, 71164, 71167, 71168, 71486, 71548, 71641, 71671, 71672, 71821, 71822, 71824, 72493, 72494,
    72626, 72628, 72829, 72862, 72892, 72896, 73253, 73279, 73406, 73441, 73559, 73574, 73576, 73708,
    73712, 73792, 73856, 73916, 73924, 73928, 73936, 73951, 73952, 73984, 74234, 74236, 74504, 75067,
    75199, 75337, 75338, 75344, 75599, 75616, 76313, 76729, 77006, 77251, 77284, 77317, 77318, 77452,
    78319, 78404, 78472, 78557, 78574, 78607, 78608, 80053, 80203, 80341, 80342, 83521]

private def properFactors : List ℕ :=
  [0, 0, 0, 0, 3, 2, 2, 0, 3, 2, 0, 3, 2, 0, 11, 3, 2, 0, 7, 3, 2, 3, 13, 11, 3, 3, 2, 0, 2, 0, 2, 2,
    0, 3, 3, 7, 2, 5, 2, 0, 3, 7, 3, 2, 0, 2, 7, 3, 2, 0, 5, 3, 2, 3, 3, 23, 3, 2, 0, 3, 11, 2, 2, 0,
    3, 2, 17, 3, 2, 0, 7, 3, 3, 23, 3, 2, 7, 2, 0, 2, 3, 11, 41, 3, 5, 3, 3, 5, 3, 2, 0, 2, 2, 19, 3,
    5, 47, 3, 2, 3, 2, 0, 17, 2, 3, 11, 2, 0, 3, 5, 3, 2, 3, 2, 0, 3, 3, 19, 3, 2, 0, 2, 5, 2, 3, 5, 2,
    0, 3, 2, 3, 2, 7, 3, 2, 0, 2, 3, 3, 37, 2, 0, 2, 0, 2, 0, 3, 3, 11, 2, 0, 2, 3, 5, 3, 2, 2, 0, 2,
    2, 3, 5, 2, 7, 5, 17, 3, 13, 5, 3, 2, 0, 2, 0, 3, 2, 47, 3, 2, 3, 23, 3, 2, 0, 3, 7, 2, 3, 13, 2,
    3, 3, 2, 7, 2, 0, 3, 2, 0, 2, 0, 2, 0, 3, 5, 3, 83, 3, 5, 3, 59, 2, 5, 2, 3, 2, 0, 3, 2, 3, 47, 3,
    5, 2, 53, 2, 13, 3, 2, 31, 7, 7, 3, 13, 3, 3, 3, 7, 3, 3, 13, 2, 2, 5, 3, 5, 3, 2, 0, 2, 19, 3, 2,
    2, 0, 3, 2, 0, 3, 37, 2, 2, 0, 3, 7, 3, 2, 5, 5, 3, 2, 2, 2, 3, 43, 2, 17, 2, 109, 3, 2, 5, 3, 7,
    5, 3, 5, 3, 7, 3, 2, 0, 3, 5, 3, 19, 3, 5, 3, 2, 2, 0, 3, 2, 3, 5, 181, 3, 7, 2, 7, 5, 2, 3, 2, 0,
    3, 17, 3, 3, 2, 3, 29, 47, 3, 3, 3, 2, 0, 3, 2, 2, 0, 2, 0, 5, 3, 2, 0, 7, 3, 2, 2, 2, 0, 5, 2, 3,
    5, 3, 5, 7, 3, 2, 83, 3, 2, 0, 2, 2, 0, 2, 5, 3, 2, 2, 0, 137, 3, 5, 3, 3, 23, 3, 7, 3, 71, 2, 0,
    3, 2, 3, 7, 2, 17, 2, 5, 3, 5, 2, 3, 2, 2, 19, 3, 2, 0, 3, 2, 2, 11, 2, 0, 3, 5, 3, 2, 3, 5, 3, 5,
    3, 149, 7, 3, 2, 0, 3, 2, 5, 3, 2, 0, 3, 2, 0, 3, 2, 2, 0, 3, 7, 2, 0, 101, 3, 3, 7, 3, 13, 3, 3,
    2, 3, 7, 2, 2, 5, 3, 2, 0, 2, 3, 7, 79, 19, 2, 2, 0, 3, 3, 2, 29, 2, 0, 5, 5, 3, 5, 2, 17, 71, 3,
    5, 3, 3, 2, 0, 173, 3, 2, 3, 179, 2, 7, 2, 0, 107, 3, 2, 3, 3, 7, 3, 2, 0, 3, 3, 2, 0, 5, 3, 2, 2,
    0, 2, 0, 3, 2, 0, 5, 3, 2, 3, 3, 5, 2, 2, 5, 2, 2, 29, 3, 3, 11, 3, 5, 5, 3, 7, 3, 2, 0, 3, 19, 3,
    11, 2, 2, 2, 0, 59, 2, 3, 2, 2, 5, 2, 3, 2, 0, 3, 2, 13, 3, 2, 3, 2, 0, 2, 2, 2, 0, 2]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
private theorem smoothCover {k : ℕ} (hk : 0 < k) (hl : k < 100001)
    (h : ∀ q, q.Prime → q ∣ k → q ∈ multipliers) : k ∈ smoothValues :=
  cover multipliers smoothValues 100001 (by decide) (by decide +kernel) k hk hl h

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
private theorem primeRow {v : ℕ} (hv : v ∈ smoothValues) (hp : (v-1).Prime) :
    v-1 ∈ universe139 := by
  let rows := smoothValues.zip properFactors
  have keys : rows.map Prod.fst = smoothValues := by decide +kernel
  rw [← keys, List.mem_map] at hv
  obtain ⟨⟨w,d⟩, hrow, rfl⟩ := hv
  have check : rows.all (fun x => decide (x.1 ≤ 2) || universe139.contains (x.1-1) ||
      decide (1 < x.2 ∧ x.2 < x.1-1 ∧ x.2 ∣ x.1-1)) = true := by decide +kernel
  have h := List.all_eq_true.mp check _ hrow
  simp only [Bool.or_eq_true, List.contains_iff_mem, decide_eq_true_eq] at h
  rcases h with (low | yes) | ⟨hd, hlt, dvd⟩
  · have := hp.two_le; omega
  · exact yes
  · rcases (Nat.dvd_prime hp).mp dvd with he | he <;> omega

private structure Rules (P : Finset ℕ) : Prop where
  prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  closed : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 17 → ∀ p ∈ P, q ∣ p+1 → q ∈ P
  unique : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 17 → ∀ p ∈ P, ∀ r ∈ P, q ∣ p+1 → q ∣ r+1 → p = r
  square : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 17 → ∀ p ∈ P, ¬ q*q ∣ p+1

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
private theorem baseList {P : Finset ℕ} (R : Rules P) (h5 : 5 ∈ P) (h139 : 139 ∈ P) :
    ∀ p ∈ P, p < 100000 → p ∈ universe139 := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hlt
    by_cases five : p = 5
    · subst p; decide
    by_cases big : p = 139
    · subst p; decide
    have allowed : ∀ q, q.Prime → q ∣ p+1 → q ∈ multipliers := by
      intro q hq hd
      by_cases two : q = 2
      · subst q; decide
      by_cases sev : q = 17
      · subst q; decide
      have qP := R.closed q hq two sev p hp hd
      have size := two_mul_le hq two (R.prime p hp).1 (R.prime p hp).2 hd
      have q2 := hq.two_le
      have small := ih q (by omega) qP (by omega)
      have row : ∀ q ∈ universe139, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ∈ multipliers := by decide +kernel
      apply row q small
      · rintro rfl; exact five (R.unique 3 hq two sev p hp 5 h5 hd (by decide))
      · rintro rfl; exact big (R.unique 5 hq two sev p hp 139 h139 hd (by decide))
      · rintro rfl; exact big (R.unique 7 hq two sev p hp 139 h139 hd (by decide))
    have mem := smoothCover (Nat.succ_pos p) (by omega) allowed
    simpa using primeRow mem (show (p+1-1).Prime by simpa using (R.prime p hp).1)

private structure Cut where
  present : List ℕ
  absent : List ℕ
  keep : List ℕ
  witnesses : List (ℕ × ℕ)

private def witnessPrimes : List ℕ := [31, 61, 67, 127, 139, 271, 277, 487, 541, 577, 991, 1951, 3967, 4153, 4447, 7687, 7873, 7933, 8431, 8893, 32257, 35911]

private theorem witnessPrime {q : ℕ} (hq : q ∈ witnessPrimes) : q.Prime := by
  simp only [witnessPrimes, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def checkRow (c : Cut) (row : ℕ × (ℕ × ℕ)) : Bool :=
  let p := row.1
  let q := row.2.1
  let r := row.2.2
  decide (p ∈ c.keep ∨ p ∈ c.absent ∨ (q ∈ witnessPrimes ∧ q ≠ 2 ∧ q ≠ 17 ∧ q ∣ p+1 ∧
    ((q < p ∧ q ∉ c.keep) ∨ q*q ∣ p+1 ∨ (r ∈ c.present ∧ r ≠ p ∧ q ∣ r+1))))

private def ceiling (V : List ℕ) : ℚ :=
  (1+1/(2:ℚ)^20)*(1+1/(17:ℚ)^4) * ((∏ p ∈ V.toFinset, (1+1/(p:ℚ))) *
    ((((100000:ℚ)+1)/(100000-1))^V.length * ((((100000:ℚ)+1)/(100000-3))^5 *
      ((17:ℚ)^5/(17^5-5)))))


private def cross (V : List ℕ) : Prop :=
  7444608315739135039223177449248109649 * (∏ p ∈ V.toFinset, (p+1)) * 100001^V.length <
    2 * (7442997103706949003301964205766213632 * (∏ p ∈ V.toFinset,p) * 99999^V.length)

private instance (V : List ℕ) : Decidable (cross V) := by unfold cross; infer_instance

private theorem cross_sound {V : List ℕ} (hp : ∀ p ∈ V, 0 < p) (hc : cross V) : ceiling V < 2 := by
  let U := ∏ p ∈ V.toFinset, (p+1)
  let D := ∏ p ∈ V.toFinset, p
  have d0 : 0 < D := Finset.prod_pos (fun p h => hp p (List.mem_toFinset.mp h))
  have pd : (0:ℚ) < D := by exact_mod_cast d0
  have w : (∏ p ∈ V.toFinset, (1+1/(p:ℚ))) = (U:ℚ)/D := by
    calc
      _ = ∏ p ∈ V.toFinset, ((p:ℚ)+1)/(p:ℚ) := by
        refine Finset.prod_congr rfl fun p h => ?_
        have pp : (0:ℚ)<p := by exact_mod_cast hp p (List.mem_toFinset.mp h)
        field_simp
      _ = _ := by
        simpa only [U, D, Nat.cast_prod, Nat.cast_add, Nat.cast_one] using
          (Finset.prod_div_distrib (s:=V.toFinset) (fun p : ℕ => (p:ℚ)+1) (fun p : ℕ => (p:ℚ)))
  have sn : (1+1/(2:ℚ)^20)*(1+1/(17:ℚ)^4) *
      ((((100000:ℚ)+1)/(100000-3))^5 * ((17:ℚ)^5/(17^5-5))) =
      (7444608315739135039223177449248109649:ℚ)/7442997103706949003301964205766213632 := by norm_num
  have id : ceiling V = ((7444608315739135039223177449248109649:ℚ)*U*100001^V.length)/(7442997103706949003301964205766213632*D*99999^V.length) := by
    unfold ceiling
    rw [w]
    rw [show ((100000:ℚ)+1)/((100000:ℚ)-1) = 100001/99999 by norm_num, div_pow]
    calc
      _ = ((1+1/(2:ℚ)^20)*(1+1/(17:ℚ)^4) *
          ((((100000:ℚ)+1)/(100000-3))^5*((17:ℚ)^5/(17^5-5)))) *
          ((U:ℚ)/D) * (100001^V.length/99999^V.length) := by ring
      _ = _ := by rw [sn]; field_simp <;> ring
  rw [id, div_lt_iff₀ (by positivity)]
  change 7444608315739135039223177449248109649*U*100001^V.length < 2*(7442997103706949003301964205766213632*D*99999^V.length) at hc
  exact_mod_cast hc

private def certified (c : Cut) : Bool :=
  decide ((universe139.zip c.witnesses).map Prod.fst = universe139) &&
    (universe139.zip c.witnesses).all (checkRow c) && decide (∀ p ∈ c.keep, 0 < p) && decide (cross c.keep)

private theorem impossible {P : Finset ℕ} (R : Rules P) (a e : ℕ)
    (ha : 20 ≤ a) (he : 4 ≤ e)
    (E : (2^a+1)*(1+17^e)*∏ p ∈ P, (p+1) = 2^(a+1)*17^e*∏ p ∈ P,p)
    (base : ∀ p ∈ P, p < 100000 → p ∈ universe139) (c : Cut) (ok : certified c = true)
    (inc : ∀ p ∈ c.present, p ∈ P) (exc : ∀ p ∈ c.absent, p ∉ P) : False := by
  simp only [certified, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨keys,check⟩,positive⟩,hc⟩ := ok
  have numeric := cross_sound positive hc
  have below : ∀ p ∈ P, p < 100000 → p ∈ c.keep := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp hlt
      have mem := base p hp hlt
      rw [← keys, List.mem_map] at mem
      obtain ⟨⟨p, q, r⟩, hrow, rfl⟩ := mem
      have chk := List.all_eq_true.mp check _ hrow
      simp only [checkRow, decide_eq_true_eq] at chk
      rcases chk with keep | ban | ⟨hq,h2,h17,hd,why⟩
      · exact keep
      · exact (exc p ban hp).elim
      · have primeQ := witnessPrime hq
        rcases why with ⟨lt,noq⟩ | square | ⟨rr,ne,dr⟩
        · exact (noq (ih q lt (R.closed q primeQ h2 h17 p hp hd) (by omega))).elim
        · exact (R.square q primeQ h2 h17 p hp square).elim
        · exact (ne (R.unique q primeQ h2 h17 r (inc r rr) p hp dr hd)).elim
  let W := fun p : ℕ => 1+1/(p:ℚ)
  have pos (p : ℕ) : 0 ≤ W p := by dsimp [W]; positivity
  have small : ∏ p ∈ P.filter (fun p => p ∈ c.keep), W p ≤ ∏ p ∈ c.keep.toFinset, W p :=
    Finset.prod_le_prod_of_subset_of_one_le
      (fun _ h => List.mem_toFinset.mpr (Finset.mem_filter.mp h).2)
      (fun p _ => pos p)
      (fun p _ _ => le_add_of_nonneg_right (show (0 : ℚ) ≤ 1/(p:ℚ) by positivity))
  have tail := upper_tail (P:=P) (X:=c.keep) (N:=100000) (J:=5) (by decide) (by decide)
    R.prime R.closed R.unique below
  have seed : (1+1/(2:ℚ)^a)*(1+1/(17:ℚ)^e) ≤ (1+1/(2:ℚ)^20)*(1+1/(17:ℚ)^4) := by
    have u : 1/(2:ℚ)^a ≤ 1/2^20 := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) ha)
    have v : 1/(17:ℚ)^e ≤ 1/17^4 := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) he)
    exact mul_le_mul (add_le_add_right u 1) (add_le_add_right v 1) (by positivity) (by norm_num)
  have bal := balance_q R.prime E
  change (1+1/(2:ℚ)^a)*(1+1/(17:ℚ)^e)*(∏ p ∈ P,W p) = 2 at bal
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ c.keep) W] at bal
  have bound := mul_le_mul seed (mul_le_mul small tail
    (Finset.prod_nonneg fun p _ => pos p) (Finset.prod_nonneg fun p _ => pos p))
    (mul_nonneg (Finset.prod_nonneg fun p _ => pos p) (Finset.prod_nonneg fun p _ => pos p))
    (by norm_num)
  rw [bal] at bound
  exact (not_lt_of_ge bound) numeric

private def omit31after139 : Cut where
  present := []
  absent := [31]
  keep := [3, 5, 7, 67, 127, 139, 271, 277, 541, 577, 1087, 1153, 2143, 2311, 4327, 4447, 4621, 8191, 8863,
    8893, 9241, 16381, 17791, 18223, 18427, 18481, 34303, 34543, 34687, 36313, 36787, 37117, 68071,
    69247, 71143, 71167, 72493, 73951, 75337, 77317, 78607, 80341]
  witnesses := [(0, 0), (0, 0), (0, 0), (0, 0), (31, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (61, 0), (0, 0),
    (0, 0), (31, 0), (0, 0), (0, 0), (61, 0), (0, 0), (0, 0), (31, 0), (31, 0), (0, 0), (0, 0), (0, 0),
    (31, 0), (31, 0), (991, 0), (3967, 0), (0, 0), (31, 0), (0, 0), (0, 0), (0, 0), (7687, 0), (61, 0),
    (487, 0), (1951, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (61, 0), (127, 0), (4153, 0), (0, 0),
    (31, 0), (0, 0), (0, 0), (61, 0), (67, 0), (0, 0), (0, 0), (0, 0), (31, 0), (31, 0), (7873, 0),
    (7933, 0), (31, 0), (32257, 0), (487, 0), (31, 0), (8431, 0), (0, 0), (0, 0), (61, 0), (0, 0), (0,
    0), (31, 0), (35911, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
private theorem omit31after139Verified : certified omit31after139 = true := by decide +kernel

private def omit61after31 : Cut where
  present := []
  absent := [61]
  keep := [3, 5, 7, 31, 67, 127, 139, 271, 277, 541, 577, 991, 1087, 1153, 2143, 2311, 3967, 4153, 4327,
    4447, 4621, 7873, 7927, 7933, 8191, 8431, 8863, 8893, 9241, 16381, 17791, 18223, 18427, 18481,
    33223, 34303, 34471, 34543, 34687, 36313, 36787, 37117, 61441, 62983, 63463, 63487, 66463, 67447,
    68071, 69247, 71143, 71167, 71671, 72493, 73951, 75337, 77317, 78607, 80341]
  witnesses := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (61, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (61, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (31, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (7687, 0), (61, 0), (487,
    0), (1951, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (61, 0), (127, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (0, 0), (61, 0), (67, 0), (0, 0), (0, 0), (0, 0), (31, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (32257, 0), (487, 0), (0, 0), (0, 0), (0, 0), (0, 0), (61, 0), (0, 0), (0, 0), (0, 0), (35911, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
private theorem omit61after31Verified : certified omit61after31 = true := by decide +kernel

private def omit67after61 : Cut where
  present := [61]
  absent := [67]
  keep := [3, 5, 7, 31, 61, 127, 139, 271, 277, 487, 541, 577, 1087, 1153, 1951, 2311, 4327, 4447, 4621,
    8191, 8863, 8893, 9241, 15493, 15583, 15607, 16381, 17791, 18427, 18481, 31231, 34543, 34687,
    35257, 36787, 69247, 70393, 71143, 71167, 73951, 75337, 78607, 80341]
  witnesses := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (31, 61), (0, 0), (0, 0), (0, 0), (67, 0), (0, 0), (31, 61), (31, 61), (0, 0), (0, 0), (0,
    0), (31, 0), (31, 61), (991, 0), (3967, 0), (0, 0), (31, 61), (0, 0), (0, 0), (0, 0), (7687, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (67, 0), (0, 0), (0, 0), (0, 0), (127, 0), (4153, 0), (67,
    0), (31, 61), (0, 0), (0, 0), (0, 0), (67, 0), (67, 0), (0, 0), (67, 0), (31, 0), (31, 61), (7873,
    0), (7933, 0), (31, 61), (32257, 0), (67, 0), (31, 61), (8431, 0), (67, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (31, 61), (35911, 0), (67, 0), (0, 0), (0, 0), (67, 0), (0, 0), (0, 0)]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
private theorem omit67after61Verified : certified omit67after61 = true := by decide +kernel

private def omit127after67 : Cut where
  present := [61]
  absent := [127]
  keep := [3, 5, 7, 31, 61, 67, 139, 271, 277, 487, 541, 577, 1087, 1153, 1951, 2143, 2311, 4327, 4447, 4621,
    8191, 8863, 8893, 9241, 15583, 15607, 16381, 17791, 18223, 18427, 18481, 31231, 34303, 34687,
    35257, 36313, 36787, 37117, 65257, 69247, 70393, 71143, 71167, 72493, 73951, 75337, 77317, 78607,
    80341]
  witnesses := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (31, 61), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (31, 61), (31, 61), (0, 0), (0, 0), (0,
    0), (31, 0), (31, 61), (991, 0), (3967, 0), (0, 0), (31, 61), (0, 0), (0, 0), (0, 0), (7687, 0),
    (127, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (127, 0), (4153, 0), (0,
    0), (31, 61), (127, 0), (0, 0), (0, 0), (67, 0), (0, 0), (0, 0), (0, 0), (31, 0), (31, 61), (7873,
    0), (7933, 0), (31, 61), (32257, 0), (0, 0), (31, 61), (8431, 0), (127, 0), (0, 0), (0, 0), (0, 0),
    (0, 0), (31, 61), (35911, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
private theorem omit127after67Verified : certified omit127after67 = true := by decide +kernel

private def omit271after2143 : Cut where
  present := [61, 277, 487, 2143]
  absent := [271]
  keep := [3, 5, 7, 31, 61, 67, 127, 139, 277, 487, 577, 1087, 1153, 2143, 2311, 4621, 8191, 8863, 9241,
    15583, 16381, 18481, 34543, 73951, 78607]
  witnesses := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (271, 0),
    (0, 0), (31, 61), (0, 0), (0, 0), (61, 487), (0, 0), (0, 0), (31, 61), (31, 61), (541, 0), (139,
    277), (0, 0), (31, 0), (31, 61), (991, 0), (3967, 0), (0, 0), (31, 61), (0, 0), (4447, 0), (0, 0),
    (7687, 0), (61, 487), (0, 0), (1951, 0), (0, 0), (139, 277), (67, 2143), (271, 0), (0, 0), (61,
    487), (127, 0), (4153, 0), (67, 2143), (31, 61), (0, 0), (271, 0), (61, 487), (67, 0), (67, 2143),
    (541, 0), (67, 2143), (31, 0), (31, 61), (7873, 0), (7933, 0), (31, 61), (32257, 0), (67, 2143),
    (31, 61), (8431, 0), (67, 2143), (541, 0), (61, 487), (8893, 0), (139, 277), (31, 61), (35911, 0),
    (67, 2143), (0, 0), (139, 277), (67, 2143), (0, 0), (139, 277)]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
private theorem omit271after2143Verified : certified omit271after2143 = true := by decide +kernel

private def omit271_2143after1153 : Cut where
  present := [61, 277, 487, 1153]
  absent := [271, 2143]
  keep := [3, 5, 7, 31, 61, 67, 127, 139, 277, 487, 577, 1087, 1153, 2311, 4621, 8191, 8863, 9241, 15583,
    16381, 18223, 18481, 34303, 34543, 37117, 65257, 68071, 73951, 78607]
  witnesses := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (271, 0),
    (0, 0), (31, 61), (0, 0), (0, 0), (61, 487), (0, 0), (0, 0), (31, 61), (31, 61), (541, 0), (139,
    277), (0, 0), (31, 0), (31, 61), (991, 0), (3967, 0), (0, 0), (31, 61), (0, 0), (4447, 0), (0, 0),
    (7687, 0), (61, 487), (0, 0), (1951, 0), (0, 0), (139, 277), (0, 0), (271, 0), (0, 0), (61, 487),
    (127, 0), (4153, 0), (0, 0), (31, 61), (0, 0), (271, 0), (61, 487), (67, 0), (271, 0), (541, 0),
    (0, 0), (31, 0), (31, 61), (7873, 0), (7933, 0), (31, 61), (32257, 0), (0, 0), (31, 61), (8431, 0),
    (0, 0), (541, 0), (61, 487), (8893, 0), (139, 277), (31, 61), (35911, 0), (541, 0), (0, 0), (139,
    277), (577, 1153), (0, 0), (139, 277)]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
private theorem omit271_2143after1153Verified : certified omit271_2143after1153 = true := by decide +kernel

private def omit271_1153after1087 : Cut where
  present := [61, 277, 487]
  absent := [271, 1153]
  keep := [3, 5, 7, 31, 61, 67, 127, 139, 277, 487, 577, 1087, 2143, 2311, 4621, 8191, 8863, 9241, 15583,
    16381, 18223, 18481, 34303, 34543, 37117, 65257, 68071, 73951, 77317, 78607]
  witnesses := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (271, 0),
    (0, 0), (31, 61), (0, 0), (0, 0), (61, 487), (0, 0), (0, 0), (31, 61), (31, 61), (541, 0), (139,
    277), (0, 0), (31, 0), (31, 61), (991, 0), (3967, 0), (0, 0), (31, 61), (0, 0), (4447, 0), (0, 0),
    (7687, 0), (61, 487), (0, 0), (1951, 0), (0, 0), (139, 277), (0, 0), (271, 0), (0, 0), (61, 487),
    (127, 0), (4153, 0), (0, 0), (31, 61), (0, 0), (271, 0), (61, 487), (67, 0), (271, 0), (541, 0),
    (0, 0), (31, 0), (31, 61), (7873, 0), (7933, 0), (31, 61), (32257, 0), (0, 0), (31, 61), (8431, 0),
    (0, 0), (541, 0), (61, 487), (8893, 0), (139, 277), (31, 61), (35911, 0), (541, 0), (0, 0), (139,
    277), (0, 0), (0, 0), (139, 277)]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
private theorem omit271_1153after1087Verified : certified omit271_1153after1087 = true := by decide +kernel

private def omit271_1087after577 : Cut where
  present := [61, 277, 487]
  absent := [271, 1087]
  keep := [3, 5, 7, 31, 61, 67, 127, 139, 277, 487, 577, 1153, 2143, 2311, 4621, 8191, 8863, 9241, 15583,
    16381, 18223, 18481, 34303, 34543, 37117, 65257, 68071, 73951, 77317, 78607]
  witnesses := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (271, 0),
    (0, 0), (31, 61), (0, 0), (0, 0), (61, 487), (0, 0), (0, 0), (31, 61), (31, 61), (541, 0), (139,
    277), (0, 0), (31, 0), (31, 61), (991, 0), (3967, 0), (0, 0), (31, 61), (0, 0), (4447, 0), (0, 0),
    (7687, 0), (61, 487), (0, 0), (1951, 0), (0, 0), (139, 277), (0, 0), (271, 0), (0, 0), (61, 487),
    (127, 0), (4153, 0), (0, 0), (31, 61), (0, 0), (271, 0), (61, 487), (67, 0), (271, 0), (541, 0),
    (0, 0), (31, 0), (31, 61), (7873, 0), (7933, 0), (31, 61), (32257, 0), (0, 0), (31, 61), (8431, 0),
    (0, 0), (541, 0), (61, 487), (8893, 0), (139, 277), (31, 61), (35911, 0), (541, 0), (0, 0), (139,
    277), (0, 0), (0, 0), (139, 277)]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
private theorem omit271_1087after577Verified : certified omit271_1087after577 = true := by decide +kernel

private def omit271_577after487 : Cut where
  present := [61, 277, 487]
  absent := [271, 577]
  keep := [3, 5, 7, 31, 61, 67, 127, 139, 277, 487, 1087, 2143, 2311, 4621, 8191, 8863, 9241, 15583, 16381,
    18223, 18481, 34303, 34543, 37117, 65257, 68071, 73951, 78607]
  witnesses := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (271, 0),
    (0, 0), (31, 61), (0, 0), (577, 0), (61, 487), (0, 0), (0, 0), (31, 61), (31, 61), (541, 0), (139,
    277), (0, 0), (31, 0), (31, 61), (991, 0), (3967, 0), (0, 0), (31, 61), (0, 0), (4447, 0), (0, 0),
    (7687, 0), (61, 487), (0, 0), (1951, 0), (0, 0), (139, 277), (0, 0), (271, 0), (0, 0), (61, 487),
    (127, 0), (4153, 0), (0, 0), (31, 61), (0, 0), (271, 0), (61, 487), (67, 0), (271, 0), (541, 0),
    (0, 0), (31, 0), (31, 61), (7873, 0), (7933, 0), (31, 61), (32257, 0), (0, 0), (31, 61), (8431, 0),
    (0, 0), (541, 0), (61, 487), (8893, 0), (139, 277), (31, 61), (35911, 0), (541, 0), (0, 0), (139,
    277), (577, 0), (0, 0), (139, 277)]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
private theorem omit271_577after487Verified : certified omit271_577after487 = true := by decide +kernel

private def omit271_487after277 : Cut where
  present := [61, 277]
  absent := [271, 487]
  keep := [3, 5, 7, 31, 61, 67, 127, 139, 277, 577, 1087, 1153, 1951, 2143, 2311, 4621, 8191, 8863, 9241,
    15493, 15607, 16381, 18223, 18481, 31231, 34303, 34543, 35257, 37117, 68071, 70393, 73951, 77317,
    78607]
  witnesses := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (271, 0),
    (0, 0), (31, 61), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (31, 61), (31, 61), (541, 0), (139, 277),
    (0, 0), (31, 0), (31, 61), (991, 0), (3967, 0), (0, 0), (31, 61), (0, 0), (4447, 0), (0, 0), (7687,
    0), (0, 0), (487, 0), (0, 0), (0, 0), (139, 277), (0, 0), (271, 0), (0, 0), (0, 0), (127, 0),
    (4153, 0), (0, 0), (31, 61), (0, 0), (271, 0), (0, 0), (67, 0), (271, 0), (541, 0), (0, 0), (31,
    0), (31, 61), (7873, 0), (7933, 0), (31, 61), (32257, 0), (487, 0), (31, 61), (8431, 0), (0, 0),
    (541, 0), (0, 0), (8893, 0), (139, 277), (31, 61), (35911, 0), (541, 0), (0, 0), (139, 277), (0,
    0), (0, 0), (139, 277)]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
private theorem omit271_487after277Verified : certified omit271_487after277 = true := by decide +kernel

private def omit271_277after127 : Cut where
  present := [61]
  absent := [271, 277]
  keep := [3, 5, 7, 31, 61, 67, 127, 139, 487, 577, 1087, 1153, 1951, 2143, 2311, 4447, 4621, 8191, 8893,
    9241, 15493, 15583, 15607, 16381, 17791, 18223, 18481, 31231, 34303, 34543, 35257, 65257, 68071,
    70393, 71143, 71167, 73951, 77317, 78607, 80341]
  witnesses := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (271, 0),
    (0, 0), (31, 61), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (31, 61), (31, 61), (541, 0), (0, 0), (0,
    0), (31, 0), (31, 61), (991, 0), (3967, 0), (0, 0), (31, 61), (277, 0), (0, 0), (0, 0), (7687, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (271, 0), (0, 0), (0, 0), (127, 0), (4153, 0), (0,
    0), (31, 61), (0, 0), (271, 0), (0, 0), (67, 0), (271, 0), (541, 0), (277, 0), (31, 0), (31, 61),
    (7873, 0), (7933, 0), (31, 61), (32257, 0), (0, 0), (31, 61), (8431, 0), (0, 0), (541, 0), (0, 0),
    (0, 0), (0, 0), (31, 61), (35911, 0), (541, 0), (0, 0), (271, 0), (0, 0), (0, 0), (0, 0)]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
private theorem omit271_277after127Verified : certified omit271_277after127 = true := by decide +kernel

end OMA.PrimeSupport139

open OMA.PrimeSupport139
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H3_R1.H1 := by
  intro n hn repeated hn5 he4 hn139 ha
  obtain ⟨d17, simples⟩ := simple_of_unique_repeated hn.2.ne' repeated
  have pr17 : Nat.Prime 17 := by norm_num
  have mem17 := Nat.mem_primeFactors.mpr ⟨pr17,d17,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn mem17 (by decide) simples
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({17} : Finset ℕ))
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  change (2^padicValNat 2 n+1)*(1+17^n.factorization 17)*(∏ p ∈ P, (p+1)) =
    2^(padicValNat 2 n+1)*17^n.factorization 17*(∏ p ∈ P, p) at E
  have he2 := (pr17.pow_dvd_iff_le_factorization hn.2.ne').mp ((repeated 17).mpr rfl).2.2
  have he : 4 ≤ n.factorization 17 := by omega
  obtain ⟨clos, _, uniq, _, _, nsq, _, _⟩ :=
    facts hP (prime_dvd_prime_pow (z:=17) (e:=n.factorization 17) pr17) E
  have R : Rules P :=
    ⟨hP, (fun q hq h2 hz => clos q hq h2 (by simpa using hz)),
     (fun q hq h2 hz => uniq q hq h2 (by simpa using hz)),
     (fun q hq h2 hz => nsq q hq h2 (by simpa using hz))⟩
  have put (p : ℕ) (pr : p.Prime) (dv : p ∣ n) (h2 : p ≠ 2) (hz : p ≠ 17) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨pr,dv,hn.2.ne'⟩⟩,
      by simpa using hz⟩
  have f5 := put 5 (by decide) hn5 (by decide) (by decide)
  have f139 := put 139 (by decide) hn139 (by decide) (by decide)
  have f3 := R.closed 3 (by decide) (by decide) (by decide) 5 f5 (by decide)
  have f7 := R.closed 7 (by decide) (by decide) (by decide) 139 f139 (by decide)
  have base := baseList R f5 f139
  have reject := impossible R (padicValNat 2 n) (n.factorization 17) ha he E base
  have f31 : 31 ∈ P := by
    by_contra no31
    exact reject omit31after139 omit31after139Verified (by intro q h; exact (List.not_mem_nil h).elim) (by intro x hx; simp only [omit31after139, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl; assumption)
  have f61 : 61 ∈ P := by
    by_contra no61
    exact reject omit61after31 omit61after31Verified (by intro q h; exact (List.not_mem_nil h).elim) (by intro x hx; simp only [omit61after31, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl; assumption)
  have f67 : 67 ∈ P := by
    by_contra no67
    exact reject omit67after61 omit67after61Verified (by intro x hx; simp only [omit67after61, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl; assumption) (by intro x hx; simp only [omit67after61, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl; assumption)
  have f127 : 127 ∈ P := by
    by_contra no127
    exact reject omit127after67 omit127after67Verified (by intro x hx; simp only [omit127after67, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl; assumption) (by intro x hx; simp only [omit127after67, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl; assumption)
  have f271 : 271 ∈ P := by
    by_contra no271
    by_cases opt277 : 277 ∈ P
    · by_cases opt487 : 487 ∈ P
      · by_cases opt577 : 577 ∈ P
        · by_cases opt1087 : 1087 ∈ P
          · by_cases opt1153 : 1153 ∈ P
            · by_cases opt2143 : 2143 ∈ P
              · exact reject omit271after2143 omit271after2143Verified (by intro x hx; simp only [omit271after2143, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption) (by intro x hx; simp only [omit271after2143, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl; assumption)
              · exact reject omit271_2143after1153 omit271_2143after1153Verified (by intro x hx; simp only [omit271_2143after1153, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption) (by intro x hx; simp only [omit271_2143after1153, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> assumption)
            · exact reject omit271_1153after1087 omit271_1153after1087Verified (by intro x hx; simp only [omit271_1153after1087, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> assumption) (by intro x hx; simp only [omit271_1153after1087, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> assumption)
          · exact reject omit271_1087after577 omit271_1087after577Verified (by intro x hx; simp only [omit271_1087after577, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> assumption) (by intro x hx; simp only [omit271_1087after577, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> assumption)
        · exact reject omit271_577after487 omit271_577after487Verified (by intro x hx; simp only [omit271_577after487, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> assumption) (by intro x hx; simp only [omit271_577after487, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> assumption)
      · exact reject omit271_487after277 omit271_487after277Verified (by intro x hx; simp only [omit271_487after277, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> assumption) (by intro x hx; simp only [omit271_487after277, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> assumption)
    · exact reject omit271_277after127 omit271_277after127Verified (by intro x hx; simp only [omit271_277after127, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl; assumption) (by intro x hx; simp only [omit271_277after127, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> assumption)
  intro p hp
  have pm : p ∈ P := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
  exact Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp pm).1)

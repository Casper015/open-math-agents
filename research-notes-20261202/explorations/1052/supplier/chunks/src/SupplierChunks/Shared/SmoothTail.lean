import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import SupplierChunks.Shared.Telescope

namespace OMA.Supplier139Shared
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem smooth_tail (Q : Finset ℕ) (N J : ℕ) (hN : 5 ≤ N) (hJ : 5 < 17^J)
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

end OMA.Supplier139Shared

import SupplierChunks.Large.CutSpec
import Mathlib

namespace OMA.ThirdSupplier139
open Finset

def ceiling (V : List ℕ) : ℚ :=
  (1+1/(2:ℚ)^20)*(1+1/(17:ℚ)^4) * ((∏ p ∈ V.toFinset, (1+1/(p:ℚ))) *
    ((((15000000:ℚ)+1)/(15000000-1))^V.length * ((((15000000:ℚ)+1)/(15000000-3))^5 *
      ((17:ℚ)^5/(17^5-5)))))

theorem cross_sound {V : List ℕ} (hp : ∀ p ∈ V, 0 < p) (hc : cross V) : ceiling V < 2 := by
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
      ((((15000000:ℚ)+1)/(15000000-3))^5 * ((17:ℚ)^5/(17^5-5))) =
      (565296867009460691701625606927542021468098609649:ℚ)/565286815295245532507009974075706863767238213632 := by norm_num
  have id : ceiling V = ((565296867009460691701625606927542021468098609649:ℚ)*U*15000001^V.length)/(565286815295245532507009974075706863767238213632*D*14999999^V.length) := by
    unfold ceiling
    rw [w]
    rw [show ((15000000:ℚ)+1)/((15000000:ℚ)-1) = 15000001/14999999 by norm_num, div_pow]
    calc
      _ = ((1+1/(2:ℚ)^20)*(1+1/(17:ℚ)^4) *
          ((((15000000:ℚ)+1)/(15000000-3))^5*((17:ℚ)^5/(17^5-5)))) *
          ((U:ℚ)/D) * (15000001^V.length/14999999^V.length) := by ring
      _ = _ := by rw [sn]; field_simp <;> ring
  rw [id, div_lt_iff₀ (by positivity)]
  change 565296867009460691701625606927542021468098609649*U*15000001^V.length < 2*(565286815295245532507009974075706863767238213632*D*14999999^V.length) at hc
  exact_mod_cast hc

end OMA.ThirdSupplier139

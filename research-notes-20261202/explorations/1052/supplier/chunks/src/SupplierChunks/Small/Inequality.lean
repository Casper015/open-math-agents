import SupplierChunks.Small.CutSpec
import Mathlib

namespace OMA.Surviving139
open Finset

def ceiling (V : List ℕ) : ℚ :=
  (1+1/(2:ℚ)^20)*(1+1/(17:ℚ)^4) * ((∏ p ∈ V.toFinset, (1+1/(p:ℚ))) *
    ((((200000:ℚ)+1)/(200000-1))^V.length * ((((200000:ℚ)+1)/(200000-3))^5 *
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
      ((((200000:ℚ)+1)/(200000-3))^5 * ((17:ℚ)^5/(17^5-5))) =
      (79407170178703792847369427984690869883:ℚ)/79397923861173039829423692967831404544 := by norm_num
  have id : ceiling V = ((79407170178703792847369427984690869883:ℚ)*U*200001^V.length)/(79397923861173039829423692967831404544*D*199999^V.length) := by
    unfold ceiling
    rw [w]
    rw [show ((200000:ℚ)+1)/((200000:ℚ)-1) = 200001/199999 by norm_num, div_pow]
    calc
      _ = ((1+1/(2:ℚ)^20)*(1+1/(17:ℚ)^4) *
          ((((200000:ℚ)+1)/(200000-3))^5*((17:ℚ)^5/(17^5-5)))) *
          ((U:ℚ)/D) * (200001^V.length/199999^V.length) := by ring
      _ = _ := by rw [sn]; field_simp <;> ring
  rw [id, div_lt_iff₀ (by positivity)]
  change 79407170178703792847369427984690869883*U*200001^V.length < 2*(79397923861173039829423692967831404544*D*199999^V.length) at hc
  exact_mod_cast hc

end OMA.Surviving139

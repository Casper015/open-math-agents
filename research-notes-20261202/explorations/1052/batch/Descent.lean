import Mathlib

namespace OMA.UnitaryDescent

/-- Numerator of the unitary abundancy product on a list of full atoms. -/
def tops (L : List ℕ) : ℕ := (L.map (fun x => x + 1)).prod

/-- The block has the same unitary abundancy as the original atom A. -/
def Block (A : ℕ) (L : List ℕ) : Prop := A * tops L = (A+1) * L.prod

private theorem odd_prod_of_mem (L : List ℕ) (h : ∀ x ∈ L, Odd x) : Odd L.prod := by
  induction L with
  | nil => exact ⟨0, rfl⟩
  | cons a L ih =>
    exact (h a (by simp)).mul (ih (fun x hx => h x (by simp [hx])))

private theorem four_dvd_tops {a b : ℕ} (t : List ℕ) (ha : Odd a) (hb : Odd b) :
    4 ∣ tops (a :: b :: t) := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  refine ⟨(u+1)*(v+1)*tops t, ?_⟩
  simp only [tops, List.map_cons, List.prod_cons]
  ring

/-- Odd atoms congruent to one modulo four cannot acquire any descendants
other than themselves in an odd abundancy-preserving block. -/
theorem rigid_odd_block (k : ℕ) (L : List ℕ) (ho : ∀ x ∈ L, Odd x)
    (h : Block (4*k+1) L) : L = [4*k+1] := by
  cases L with
  | nil => simp [Block, tops] at h <;> omega
  | cons a t =>
    cases t with
    | nil =>
      simp [Block, tops] at h
      have he : a = 4*k+1 := by nlinarith only [h]
      simp [he]
    | cons b t =>
      have h4 := four_dvd_tops t (ho a (by simp)) (ho b (by simp))
      obtain ⟨z, hz⟩ := h4
      obtain ⟨u, hu⟩ := odd_prod_of_mem _ ho
      change (4*k+1)*tops (a::b::t) = (4*k+1+1)*(a::b::t).prod at h
      rw [hz, hu] at h
      have he : (4*k+1+1)*(2*u+1) = 4*(2*k*u+k+u)+2 := by ring
      rw [he, show (4*k+1)*(4*z) = 4*((4*k+1)*z) by ring] at h
      omega

private theorem pair_three {x y : ℕ} (hx : Odd x) (hy : Odd y) (lx : 1 < x)
    (ly : 1 < y) (h : 3*((x+1)*(y+1)) = 4*(x*y)) :
    (x = 5 ∧ y = 9) ∨ (x = 9 ∧ y = 5) := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  have small : x ≤ 5 ∨ y ≤ 5 := by
    by_contra! hn
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le (show 7 ≤ x by omega)
    obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le (show 7 ≤ y by omega)
    rw [hv, hw] at h
    nlinarith only [h, Nat.zero_le (v*w), Nat.zero_le v, Nat.zero_le w]
  rcases small with hs | hs
  · rcases (show x = 3 ∨ x = 5 by omega) with rfl | rfl <;> omega
  · rcases (show y = 3 ∨ y = 5 by omega) with rfl | rfl <;> omega

/-- This classification needs only odd integer entries greater than one. -/
theorem odd_four_thirds (L : List ℕ) (ho : ∀ x ∈ L, Odd x)
    (hp : ∀ x ∈ L, 1 < x) (h : Block 3 L) :
    L = [3] ∨ L = [5,9] ∨ L = [9,5] := by
  rcases L with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩
  · norm_num [Block, tops] at h
  · simp [Block, tops] at h
    have hx : x = 3 := by omega
    simp [hx]
  · have he : 3*((x+1)*(y+1)) = 4*(x*y) := by simpa [Block, tops] using h
    rcases pair_three (ho x (by simp)) (ho y (by simp)) (hp x (by simp))
      (hp y (by simp)) he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  · obtain ⟨v, hv⟩ := odd_prod_of_mem _ ho
    obtain ⟨u, hu⟩ := ho x (by simp)
    obtain ⟨w, hw⟩ := four_dvd_tops t (ho y (by simp)) (ho z (by simp))
    change 3*((x+1)*tops (y::z::t)) = 4*(x::y::z::t).prod at h
    rw [hu, hw] at h
    rw [hu] at hv
    rw [hv] at h
    have he : 3*((2*u+1+1)*(4*w)) = 8*(3*(u+1)*w) := by ring
    rw [he] at h
    omega

/-- For a full unitary-perfect product split into even-root and odd-root lists,
the odd list alone decides whether both lists refine the two atoms of six. -/
theorem seed_six_partition (E O : List ℕ) (ho : ∀ x ∈ O, Odd x)
    (hp : ∀ x ∈ O, 1 < x)
    (hN : tops E * tops O = 2*(E.prod*O.prod)) :
    (Block 2 E ∧ Block 3 O) ↔ O = [3] ∨ O = [5,9] ∨ O = [9,5] := by
  constructor
  · intro h
    exact odd_four_thirds O ho hp h.2
  · intro h
    rcases h with rfl | rfl | rfl <;> constructor <;>
      norm_num [Block, tops] at hN ⊢ <;> omega

end OMA.UnitaryDescent

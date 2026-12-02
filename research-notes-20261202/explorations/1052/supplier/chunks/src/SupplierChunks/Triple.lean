import SupplierChunks.Small.Result
import SupplierChunks.Large.Result


theorem OMA.case139_triple_split (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (hn5 : 5 ∣ n) (he4 : 4 ∣ n.factorization 17) (hn139 : 139 ∣ n)
    (ha : 20 ≤ padicValNat 2 n)
    (five : ∀ p ∈ ({31,61,67,127,271} : Finset ℕ), p ∣ n) :
    277 ∣ n ∨ (487 ∣ n ∧ 541 ∣ n ∧ 577 ∣ n) := by
  rcases OMA.case139_must_277_or_487 n hn repeated hn5 he4 hn139 ha five with h | h
  · exact Or.inl h
  rcases OMA.case139_supplier_split n hn repeated hn5 he4 hn139 ha five with d | d
  · exact Or.inl d
  exact Or.inr ⟨h,d⟩

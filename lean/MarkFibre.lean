import MarkRepresent
namespace Marks

variable {L R : Type*} [SemilatticeSup L] [SemilatticeSup R] (q : L → R)

def FiniteSeparation : Prop :=
  ∀ x y, q x = q y → {D ∈ required (fibre q) |
    (x ∈ D ∧ y ∉ D) ∨ (y ∈ D ∧ x ∉ D)}.Finite

theorem outside {x y : L} (h : (code q x \ code q y).Finite) :
    q x ≤ q y := by
  by_contra hn
  let f : ℕ → (Set L) ⊕ (R × ℕ) := fun n => Sum.inr (q y,n)
  have hf : Function.Injective f := by
    intro i j hij
    simpa [f] using hij
  have sub : Set.range f ⊆ code q x \ code q y := by
    rintro _ ⟨i, rfl⟩
    exact ⟨hn,fun h' => h' (le_refl (q y))⟩
  exact Set.infinite_range_of_injective hf (h.subset sub)

theorem inside (hs : FiniteSeparation q) {x y : L} (he : q x = q y) :
    (code q x \ code q y).Finite := by
  apply ((hs x y he).image (Sum.inl (β := R × ℕ))).subset
  rintro (D | ⟨r,i⟩) ⟨hx,hy⟩
  · have h' : y ∈ D := by
      by_contra hn
      exact hy ⟨hx.1,hn⟩
    exact ⟨D,⟨hx.1, Or.inr ⟨h',hx.2⟩⟩,rfl⟩
  · have hn : ¬ q y ≤ r := by
      rw [← he]
      exact hx
    exact False.elim (hy hn)

theorem diff_iff (hs : FiniteSeparation q) (x y : L) :
    (code q x \ code q y).Finite ∧ (code q y \ code q x).Finite ↔ q x = q y :=
  ⟨fun h => le_antisymm (outside q h.1) (outside q h.2),
    fun h => ⟨inside q hs h, inside q hs h.symm⟩⟩


theorem realization_iff (pres : ∀ x y, q (x ⊔ y) = q x ⊔ q y) :
    FiniteSeparation q ↔
    ∃ P : L → Set ((Set L) ⊕ (R × ℕ)), View P ∧ ∀ x y,
      (P x \ P y).Finite ∧ (P y \ P x).Finite ↔ q x = q y := by
  constructor
  · intro hs
    exact ⟨code q,code_view q pres,diff_iff q hs⟩
  · rintro ⟨P,hv,hh⟩ x y he
    exact finite_separation hv (fibre q)
      (fun u v h => ((hh u v).mpr h).2) he he.symm

#print axioms outside
#print axioms inside
#print axioms diff_iff
#print axioms realization_iff
end Marks

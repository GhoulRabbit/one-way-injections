import MarkRepresent

namespace Marks
variable {L : Type*} [DistribLattice L] {D : Set L} {a b c : L}

def enlarge (D : Set L) (a : L) : Set L := {u | ∃ i ∈ D, u ≤ a ⊔ i}

theorem enlarged (hd : LowerJoin D) :
    LowerJoin (enlarge D a) := by
  constructor
  · rintro x y h ⟨i,hi,h'⟩
    exact ⟨i,hi,h.trans h'⟩
  · rintro x ⟨i,hi,hx⟩ y ⟨j,hj,hy⟩
    exact ⟨i ⊔ j, hd.join i hi j hj, sup_le
      (hx.trans (sup_le_sup_left le_sup_left _))
      (hy.trans (sup_le_sup_left le_sup_right _))⟩

theorem bounds (hd : MaxAvoid D c) (ne : D.Nonempty) (ha : a ∉ D) :
    ∃ i ∈ D, c ≤ a ⊔ i := by
  by_contra hn
  have sub : D ⊆ enlarge D a := fun i hi => ⟨i,hi,le_sup_right⟩
  have he := hd.2.2 _ (enlarged hd.1) sub hn
  obtain ⟨d,hd'⟩ := ne
  apply ha
  rw [← he]
  exact ⟨d,hd',le_sup_left⟩

theorem prime (hd : MaxAvoid D c) (ne : D.Nonempty)
    (ha : a ∉ D) (hb : b ∉ D) : a ⊓ b ∉ D := by
  intro hab
  obtain ⟨i,hi,hci⟩ := bounds hd ne ha
  obtain ⟨j,hj,hcj⟩ := bounds hd ne hb
  have h : c ≤ (a ⊓ b) ⊔ (i ⊔ j) := by
    rw [sup_inf_right]
    exact le_inf (hci.trans (sup_le le_sup_left (le_sup_left.trans le_sup_right)))
      (hcj.trans (sup_le le_sup_left (le_sup_right.trans le_sup_right)))
  exact hd.2.1 (hd.1.lower _ _ h (hd.1.join _ hab _ (hd.1.join i hi j hj)))

theorem separate {x y : L} (h : ¬ x ≤ y) :
    ∃ D : Set L, y ∈ D ∧ x ∉ D ∧ LowerJoin D ∧
      ∀ a b, a ∉ D → b ∉ D → a ⊓ b ∉ D := by
  obtain ⟨D,hy,hd⟩ := max_avoiding y x h
  exact ⟨D,hy,hd.2.1,hd.1,fun _ _ => prime hd ⟨y,hy⟩⟩

#print axioms enlarged
#print axioms bounds
#print axioms prime
#print axioms separate
end Marks

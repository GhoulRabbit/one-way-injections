import CarrierStep

/-! A forced coordinate for each maximal avoiding ideal.
This is the necessity argument in the finite difference criterion. -/

namespace Marks
variable {L ι : Type*} [SemilatticeSup L]

structure View (P : L → Set ι) : Prop where
  order : ∀ x y, x ≤ y ↔ P x ⊆ P y
  join : ∀ x y, P (x ⊔ y) = P x ∪ P y

structure LowerJoin (D : Set L) : Prop where
  lower : ∀ x y, x ≤ y → y ∈ D → x ∈ D
  join : ∀ x ∈ D, ∀ y ∈ D, x ⊔ y ∈ D

def MaxAvoid (D : Set L) (y : L) : Prop :=
  LowerJoin D ∧ y ∉ D ∧ ∀ E : Set L, LowerJoin E → D ⊆ E → y ∉ E → E = D

variable {D : Set L} {P : L → Set ι} {x y : L}

theorem collect (h : View P) (d : LowerJoin D) (hx : x ∈ D)
    (s : Finset ι) (hs : ∀ i ∈ s, ∃ z ∈ D, i ∈ P z) :
    ∃ z ∈ D, x ≤ z ∧ ∀ i ∈ s, i ∈ P z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨x,hx,le_rfl, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨z,hz,xz,sz⟩ := ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))
    obtain ⟨w,hw,wi⟩ := hs i (Finset.mem_insert_self i s)
    refine ⟨z ⊔ w,d.join z hz w hw, xz.trans le_sup_left, ?_⟩
    intro j hj
    rw [h.join]
    rcases Finset.mem_insert.mp hj with rfl|hj'
    · exact Or.inr wi
    · exact Or.inl (sz j hj')

def zeroAt (P : L → Set ι) (i : ι) : Set L := {z | i ∉ P z}

theorem zeroAt_ideal (h : View P) (i : ι) : LowerJoin (zeroAt P i) := by
  constructor
  · intro x y hxy hy
    exact fun hi => hy ((h.order x y).mp hxy hi)
  · intro x hx y hy
    show i ∉ P (x ⊔ y)
    rw [h.join]
    exact fun hs => hs.elim hx hy


theorem forced (h : View P) (hd : MaxAvoid D y) (hx : x ∈ D)
    (fin : (P y \ P x).Finite) : ∃ i ∈ (P y \ P x), zeroAt P i = D := by
  classical
  by_contra hno
  have hs : ∀ i ∈ fin.toFinset, ∃ z ∈ D, i ∈ P z := by
    intro i hi
    have he : i ∈ P y \ P x := fin.mem_toFinset.mp hi
    by_contra hn
    have inc : D ⊆ zeroAt P i := fun z hz hz' => hn ⟨z,hz,hz'⟩
    have hy : y ∉ zeroAt P i := fun hh => hh he.1
    exact hno ⟨i,he,hd.2.2 _ (zeroAt_ideal h i) inc hy⟩
  obtain ⟨z,hz,xz,sz⟩ := collect h hd.1 hx fin.toFinset hs
  have inc : P y ⊆ P z := by
    intro i hi
    by_cases hxi : i ∈ P x
    · exact (h.order x z).mp xz hxi
    · exact sz i (fin.mem_toFinset.mpr ⟨hi,hxi⟩)
  exact hd.2.1 (hd.1.lower y z ((h.order y z).mpr inc) hz)


def required (rel : L → L → Prop) : Set (Set L) :=
  {D | ∃ u v, u ≤ v ∧ rel u v ∧ u ∈ D ∧ MaxAvoid D v}

theorem finite_separation (h : View P) (rel : L → L → Prop)
    (small : ∀ u v, rel u v → (P v \ P u).Finite)
    (xy : rel x y) (yx : rel y x) :
    {D ∈ required rel | (x ∈ D ∧ y ∉ D) ∨ (y ∈ D ∧ x ∉ D)}.Finite := by
  apply (((small x y xy).union (small y x yx)).image (zeroAt P)).subset
  rintro D ⟨⟨u,v,_,huv,hu,hd⟩,hsep⟩
  obtain ⟨i,_,rfl⟩ := forced h hd hu (small u v huv)
  refine ⟨i, ?_, rfl⟩
  rcases hsep with h'|h'
  · exact Or.inl ⟨not_not.mp h'.2, h'.1⟩
  · exact Or.inr ⟨not_not.mp h'.2, h'.1⟩

#print axioms collect
#print axioms zeroAt_ideal
#print axioms forced
#print axioms finite_separation

end Marks

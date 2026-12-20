import MarkIdeals
import Mathlib.Order.Zorn

/-! The set-valued criterion. A homomorphism q supplies the
congruence. Here the represented sets need not be computable. -/
namespace Marks

variable {L R : Type*} [SemilatticeSup L] [SemilatticeSup R]

theorem max_avoiding (x y : L) (h : ¬ y ≤ x) :
    ∃ D : Set L, x ∈ D ∧ MaxAvoid D y := by
  let T := {D : Set L | LowerJoin D ∧ y ∉ D}
  have chain : ∀ c ⊆ T, IsChain (fun a b => a ⊆ b) c → c.Nonempty →
      ∃ ub ∈ T, ∀ s ∈ c, s ⊆ ub := by
    intro c sub hc _
    refine ⟨⋃₀ c, ⟨⟨?_,?_⟩,?_⟩, fun _ hs => Set.subset_sUnion_of_mem hs⟩
    · intro a b hab hb
      obtain ⟨D,hd,hb'⟩ := Set.mem_sUnion.mp hb
      exact Set.mem_sUnion.mpr ⟨D,hd,(sub hd).1.lower _ _ hab hb'⟩
    · intro a ha b hb
      obtain ⟨D,hd,ha'⟩ := Set.mem_sUnion.mp ha
      obtain ⟨E,he,hb'⟩ := Set.mem_sUnion.mp hb
      obtain ⟨F,hf,df,ef⟩ := hc.directedOn D hd E he
      exact Set.mem_sUnion.mpr ⟨F,hf,(sub hf).1.join _ (df ha') _ (ef hb')⟩
    · intro hy
      obtain ⟨D,hd,hy'⟩ := Set.mem_sUnion.mp hy
      exact (sub hd).2 hy'
  have h0 : Set.Iic x ∈ T :=
    ⟨⟨fun _ _ h₁ h₂ => le_trans h₁ h₂, fun _ h₁ _ h₂ => sup_le h₁ h₂⟩, h⟩
  obtain ⟨D, ini, hd⟩ := zorn_subset_nonempty T chain (Set.Iic x) h0
  exact ⟨D, ini (le_refl x), hd.1.1, hd.1.2,
    fun _ he sub hn => (hd.eq_of_le ⟨he,hn⟩ sub).symm⟩

variable (q : L → R)

def fibre (x y : L) : Prop := q x = q y

def code (x : L) : Set ((Set L) ⊕ (R × ℕ))
  | .inl D => D ∈ required (fibre q) ∧ x ∉ D
  | .inr (r,_) => ¬ q x ≤ r

omit [SemilatticeSup R] in
theorem lower_char {D : Set L} (hD : D ∈ required (fibre q)) :
    LowerJoin D := by
  obtain ⟨_,_,_,_,_,h⟩ := hD
  exact h.1

variable (pres : ∀ a b, q (a ⊔ b) = q a ⊔ q b)
include pres

theorem code_join (x y : L) :
    code q (x ⊔ y) = code q x ∪ code q y := by
  apply Set.ext
  rintro (D|⟨r,j⟩)

  · change (D ∈ required (fibre q) ∧ x ⊔ y ∉ D) ↔
      (D ∈ required (fibre q) ∧ x ∉ D) ∨ (D ∈ required (fibre q) ∧ y ∉ D)
    by_cases h : D ∈ required (fibre q)
    · have hd := lower_char q h
      have eq : x ⊔ y ∈ D ↔ x ∈ D ∧ y ∈ D :=
        ⟨fun hh => ⟨hd.lower _ _ le_sup_left hh, hd.lower _ _ le_sup_right hh⟩,
          fun hh => hd.join _ hh.1 _ hh.2⟩
      simp only [eq,h, true_and, not_and_or]
    · simp [h]
  · change (¬ q (x ⊔ y) ≤ r) ↔ (¬ q x ≤ r) ∨ (¬ q y ≤ r)
    rw [pres, sup_le_iff, not_and_or]

theorem code_view : View (code q) := by
  refine ⟨?_, code_join q pres⟩
  intro x y
  constructor
  · intro h
    have eq := code_join q pres x y
    rw [sup_eq_right.mpr h] at eq
    intro i hi
    exact eq.symm ▸ (show i ∈ code q x ∪ code q y from Or.inl hi)
  · intro sub
    by_contra h
    have hq : q x ≤ q y := by
      by_contra hn
      have hh : Sum.inr (q y,0) ∈ code q x := hn
      exact sub hh (le_refl (q y))

    have he : fibre q y (x ⊔ y) := by
      unfold fibre
      rw [pres, sup_eq_right.mpr hq]
    obtain ⟨D,hy,hd⟩ := max_avoiding y (x ⊔ y) (fun h' => h (le_sup_left.trans h'))
    have hi : Sum.inl D ∈ code q x :=
      ⟨⟨y,_,le_sup_right,he,hy,hd⟩, fun hx => hd.2.1 (hd.1.join x hx y hy)⟩
    exact (sub hi).2 hy

#print axioms lower_char
#print axioms max_avoiding
#print axioms code_join
#print axioms code_view
end Marks

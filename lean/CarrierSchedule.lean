import CarrierGuard

/-! Laminar lifetimes of trials. The observation horizon is finite.
Give unfinished trials a common terminal time and no marker.
The rule for a completed trial reads a bit saying that its protected
test hit. A slot with no release has marker false. -/

namespace Carrier
noncomputable section
open Tag

structure Timing where
  start : ℕ → ℕ
  finish : ℕ → ℕ
  fired : ℕ → Prop
  order : Monotone start
  nested : ∀ i j, i < j → start j < finish i → fired j → finish j ≤ finish i

namespace Timing
variable (u : Timing) (b : Track)

def Clear (x : Track) (j : ℕ) : Prop :=
  ∀ i < j, u.finish j ≤ u.finish i → x i ≠ A

def recover (test : ℕ → Bool) : Rule := by
  classical
  exact fun j x t =>
    if u.Clear x j ∧ test j = true ∧ t = b j then A else t

theorem causal (test : ℕ → Bool) : Causal (u.recover b test) := by
  intro j x x' t h
  have he : u.Clear x j ↔ u.Clear x' j := by
    constructor
    · intro hx i hi hf
      rw [← h i hi]
      exact hx i hi hf
    · intro hx i hi hf
      rw [h i hi]
      exact hx i hi hf
  unfold recover
  split
  · rename_i hv
    rw [if_pos ⟨he.mp hv.1, hv.2⟩]
  · rename_i hv
    rw [if_neg (fun h' => hv ⟨he.mpr h'.1, h'.2⟩)]

theorem protected_frame {p : Finset ℕ} {time : ℕ}
    (openAt : ∀ i ∈ p, u.start i ≤ time ∧ time < u.finish i)
    {x y : Track} {test recorded : ℕ → Bool}
    (actual : ∀ j, x j = u.recover b test j x (y j))
    (ht : ∀ j, test j = true → u.fired j)
    (known : ∀ j ∉ p, test j = recorded j) :
    Compatible p (u.recover b recorded) b x y := by
  classical
  constructor
  · intro i hi
    simpa only [recover, known i hi] using actual i
  · intro i hi d
    have ha := actual i
    unfold recover at ha
    split at ha
    · rename_i h
      refine ⟨ha, h.2.2, ?_⟩
      intro j hj lt
      exact h.1 j lt (u.nested j i lt
        (lt_of_le_of_lt (openAt i hi).1 (openAt j hj).2) (ht i h.2.1))
    · exact False.elim (d ha)


theorem variants {p : Finset ℕ} {time : ℕ}
    (openAt : ∀ i ∈ p, u.start i ≤ time ∧ time < u.finish i)
    (y : Track) (recorded : ℕ → Bool) (s : Finset Track)
    (possible : ∀ x ∈ s, ∃ test : ℕ → Bool,
      (∀ j, x j = u.recover b test j x (y j)) ∧
      (∀ j, test j = true → u.fired j) ∧
      (∀ j ∉ p, test j = recorded j)) :
    s.card ≤ p.card + 1 := by
  refine reverse_count (u.causal b recorded) s ?_ (y := y) (b := b)
  intro x hx
  obtain ⟨_, hx',ht,hk⟩ := possible x hx
  exact u.protected_frame b openAt hx' ht hk

#print axioms causal
#print axioms protected_frame
#print axioms variants
end Timing
end
end Carrier

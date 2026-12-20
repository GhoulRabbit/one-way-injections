import CarrierStep

/-! For the prefix comparisons only a single block can be incomplete.
This file treats the order-theoretic step. Cost a b n is the advice
needed to produce the prefix of a from the prefix of b at n. -/
namespace Marks

variable {α : Type*}

def below (cost : α → α → ℕ → ℕ) (a b : α) : Prop :=
  ∃ k : ℕ, ∀ n, cost a b n ≤ k

def nearOne (cost : α → α → ℕ → ℕ) (v p q : α) : Prop :=
  ∃ k : ℕ, ∀ n, cost v p n ≤ k ∨ cost v q n ≤ k

variable (cost : α → α → ℕ → ℕ)
variable {p q v : α}

def composeBound (cost : α → α → ℕ → ℕ) : Prop :=
  ∀ a b c k j, ∃ d, ∀ n, cost a b n ≤ k → cost b c n ≤ j → cost a c n ≤ d

theorem join_full (compose : composeBound cost)
    (left : below cost p v) (right : below cost q v) (sel : nearOne cost v p q)
    (w : α) : below cost v w ↔ below cost p w ∧ below cost q w := by
  obtain ⟨i,hi⟩ := left
  obtain ⟨j,hj⟩ := right
  obtain ⟨k,hk⟩ := sel
  constructor
  · rintro ⟨l,hl⟩
    obtain ⟨r,hr⟩ := compose p v w i l
    obtain ⟨t,ht⟩ := compose q v w j l
    exact ⟨⟨r,fun n => hr n (hi n) (hl n)⟩,⟨t,fun n => ht n (hj n) (hl n)⟩⟩
  · rintro ⟨⟨r,hr⟩, ⟨t,ht⟩⟩
    obtain ⟨a,ha⟩ := compose v p w k r
    obtain ⟨b,hb⟩ := compose v q w k t
    refine ⟨max a b, fun n => ?_⟩
    rcases hk n with h|h
    · exact (ha n h (hr n)).trans (le_max_left _ _)
    · exact (hb n h (ht n)).trans (le_max_right _ _)

theorem meet_full (compose : composeBound cost)
    (left : below cost v p) (right : below cost v q)
    (sel : ∃ k, ∀ n, cost p v n ≤ k ∨ cost q v n ≤ k)
    (w : α) : below cost w v ↔ below cost w p ∧ below cost w q := by
  let rev := fun a b => cost b a
  have hc : composeBound rev := by
    intro a b c k j
    obtain ⟨d,hd⟩ := compose c b a j k
    exact ⟨d, fun n u z => hd n z u⟩
  exact join_full rev hc left right sel w

def gap (f : α → ℕ → ℕ) (a b : α) (n : ℕ) := f a n - f b n

theorem gap_compose (f : α → ℕ → ℕ) : composeBound (gap f) := by
  intro a b c k j
  refine ⟨k+j, fun n => ?_⟩
  unfold gap
  omega

#print axioms join_full
#print axioms meet_full
#print axioms gap_compose
end Marks

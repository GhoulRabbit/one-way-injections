import MarkBlock

/-! A cut is represented by integer division by d (the number of
completions of the incomplete word). No guesses about the suffix
are needed beyond the bounded lists below. -/
namespace Marks

theorem borrow (v d : ℕ) (hd : 0 < d) :
    (v-1)/d = v/d ∨ (v-1)/d = v/d-1 := by
  have h := Nat.div_le_div_right (c := d) (Nat.sub_le v 1)
  have h' := Nat.div_le_div_right (c := d) (show v ≤ v-1+d by omega)
  rw [Nat.add_div_right _ hd] at h'
  exact (show ∀ a b : ℕ, a ≤ b → b ≤ a+1 → a = b ∨ a = b-1 from by
    intros; omega) _ _ h h'

def firstList (q d V : ℕ) : Finset ℕ :=
  {0,V,if V = 0 then (q-1)/d else V-1}

def prior (q v : ℕ) := if v = 0 then q-1 else v-1
def secondList (q d v W : ℕ) : Finset (ℕ × ℕ) :=
  {(0,v/d), (v,W), (prior q v,W), (v,W-1), (prior q v,W-1)}

theorem first_spec (q d v w : ℕ) (hd : 0 < d) :
    (back q v w).1 / d ∈ firstList q d (v/d) := by
  have hb := borrow v d hd
  by_cases h0 : v = 0
  · subst v
    by_cases e : w = 0 <;> simp [back, firstList, e]
  by_cases e : v/d = 0
  · rw [e] at hb
    have hh : (v-1)/d = 0 := by simpa using hb
    by_cases hw : w = 0
    · simp [back, firstList, hw]
    by_cases hw' : w < v <;> simp [back, firstList, h0, hw, hw', hh, e]
  by_cases hw : w = 0
  · simp [back, firstList, hw]
  by_cases hw' : w < v
  · simp [back, firstList, hw, hw', h0, e]
    exact Or.inr hb
  · simp [back, firstList, h0, hw, hw']

theorem second_spec (q d v w : ℕ) (hd : 0 < d) :
    ((back q v w).1, (back q v w).2 / d) ∈ secondList q d v (w/d) := by
  have hb := borrow w d hd
  unfold back
  split_ifs <;> simp_all [secondList, prior] <;> omega


theorem first_bound (q d V : ℕ) : (firstList q d V).card ≤ 3 := by
  unfold firstList
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)

theorem second_bound (q d v W : ℕ) : (secondList q d v W).card ≤ 5 := by
  unfold secondList
  apply (Finset.card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (Finset.card_insert_le _ _).trans
  apply Nat.succ_le_succ
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)

#print axioms borrow
#print axioms first_spec
#print axioms second_spec
#print axioms first_bound
#print axioms second_bound

end Marks

import CarrierStep

/-! Liu's finite permutation from Claim 2.1, written with the single
possible overflow made explicit. q is the size of the alphabet. -/

namespace Marks

def perm (q x y : ℕ) : ℕ × ℕ :=
  if x = 0 then (y,0)
  else if y < x then (if x + 1 = q then 0 else x+1, y+1)
  else (x,y)

def back (q v w : ℕ) : ℕ × ℕ :=
  if w = 0 then (0,v)
  else if v = 0 then (q-1,w-1)
  else if w < v then (v-1,w-1)
  else (v,w)

variable {q x y v w : ℕ}

theorem back_perm (q x y : ℕ) :
    back q (perm q x y).1 (perm q x y).2 = (x,y) := by
  unfold perm back
  split_ifs <;> simp_all
  omega

theorem perm_back (hv : v < q) (hw : w < q) :
    perm q (back q v w).1 (back q v w).2 = (v,w) := by
  unfold back perm
  split_ifs <;> simp_all <;> omega

theorem perm_range (hx : x < q) (hy : y < q) :
    (perm q x y).1 < q ∧ (perm q x y).2 < q := by
  unfold perm
  split_ifs <;> simp only <;> omega

theorem back_range (hv : v < q) (hw : w < q) :
    (back q v w).1 < q ∧ (back q v w).2 < q := by
  unfold back
  split_ifs <;> simp only <;> omega

theorem detects (q x y : ℕ) : (perm q x y).2 = 0 ↔ x = 0 := by
  unfold perm
  split_ifs <;> simp_all
  omega

#print axioms back_perm
#print axioms perm_back
#print axioms perm_range
#print axioms back_range
#print axioms detects

end Marks

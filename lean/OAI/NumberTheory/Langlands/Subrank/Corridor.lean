module

public import OAI.NumberTheory.Langlands.RankedGrade
import Mathlib.Tactic.Linarith

/-!
# Corridor gaps for mixed grades

Use two filtrations in one modular lattice. On the intervals a≤b and c≤d,
their common mass is `gap(b∧d,a∨c)`. For comparisons here measure a double
grade mismatch between x,y by

```
   gap(x∧(b∧d), y∨(a∨c)).
```

Superadditivity is automatic, and the triangle inequality through m holds
as soon as m is tight with respect to the corridor faces (in an appropriate
sense, supplied in applications by a balance condition).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Subrank

variable {L : Type*} [Lattice L] (r : Subrank L)
variable {a b c d : L}

/-- Common mass. -/
def common (a b c d : L) : ℝ := r.gap (b ⊓ d) (a ⊔ c)

theorem common_symm (a b c d) : r.common a b c d = r.common c d a b := by
  rw [common,common,inf_comm,sup_comm]

theorem common_diag (a c d) : r.common a a c d = 0 :=
  r.gap_of_le (inf_le_left.trans le_sup_left)

section
variable [IsModularLattice L]

theorem common_eq (ab : a ≤ b) (cd : c ≤ d) :
    r.common a b c d = (r (b ⊓ d) - r (a ⊓ d)) - (r (b ⊓ c) - r (a ⊓ c)) := by
  rw [common,gap,inf_assoc, ← inf_sup_assoc_of_le _ cd,
    sup_comm (d ⊓ a), ← inf_sup_assoc_of_le _ (inf_le_right.trans ab), inf_comm d a]
  have e := r.mod (b ⊓ c) (a ⊓ d)
  rw [inf_inf_inf_comm, inf_eq_right.mpr ab, inf_eq_left.mpr cd] at e
  linarith only [e]

theorem common_sum {e} (ab : a ≤ b) (be : b ≤ e) (cd : c ≤ d) :
    r.common a b c d + r.common b e c d = r.common a e c d := by
  rw [r.common_eq ab cd, r.common_eq be cd, r.common_eq (ab.trans be) cd]
  abel

theorem common_sum' {e} (ab : a ≤ b) (cd : c ≤ d) (de : d ≤ e) :
    r.common a b c d + r.common a b d e = r.common a b c e := by
  rw [r.common_symm a b c d, r.common_symm a b d e, r.common_sum cd de ab,
    r.common_symm]

end

theorem gap_chain (x y z : L) :
    r.gap x z ≤ r.gap x y + r.gap (x ⊓ y) z := by
  rw [gap,gap,gap,sub_add_sub_cancel]
  exact sub_le_sub_left (r.mono (inf_le_inf inf_le_left le_rfl)) _

theorem gap_join_drop (x y : L) (h : a ≤ y) :
    r.gap (x ⊔ a) y = r.gap x y := by
  rw [r.gap_eq,r.gap_eq,sup_assoc,sup_eq_right.mpr h]

theorem gap_split (x y t : L) :
    r.gap (x ⊓ t) y + r.gap x (y ⊔ t) ≤ r.gap x y := by
  have h := r.gap_sup_inf x y t t
  rw [r.gap_join_drop _ _ le_sup_right, gap_self, add_zero, add_comm] at h
  exact le_trans (add_le_add (r.gap_mono le_rfl inf_le_left) le_rfl) h

def corridor (x y a b : L) : ℝ := r.gap (x ⊓ b) (y ⊔ a) + r.gap (y ⊓ b) (x ⊔ a)

theorem corridor_comm (x y a b) : r.corridor x y a b = r.corridor y x a b :=
  add_comm ..

theorem corridor_nonneg (x y a b) : 0 ≤ r.corridor x y a b :=
  add_nonneg (r.gap_nonneg ..) (r.gap_nonneg ..)

theorem corridor_zero (x y) (le : b ≤ a) : r.corridor x y a b = 0 := by
  have h (x y) : x ⊓ b ≤ y ⊔ a := inf_le_right.trans (le.trans le_sup_right)
  rw [corridor,r.gap_of_le (h ..),r.gap_of_le (h ..),zero_add]

theorem corridor_mono (x y) (ca : c ≤ a) (bd : b ≤ d) :
    r.corridor x y a b ≤ r.corridor x y c d :=
  add_le_add (r.gap_mono (inf_le_inf le_rfl bd) (sup_le_sup le_rfl ca))
    (r.gap_mono (inf_le_inf le_rfl bd) (sup_le_sup le_rfl ca))

theorem corridor_split (x y a b t) :
    r.corridor x y a (b ⊓ t) + r.corridor x y (a ⊔ t) b ≤ r.corridor x y a b := by
  rw [corridor,corridor,corridor, add_add_add_comm, ← inf_assoc, ← inf_assoc y,
    ← sup_assoc, ← sup_assoc]
  exact add_le_add (r.gap_split ..) (r.gap_split ..)

theorem corridor_split_col {e} (x y a b) (cd : c ≤ d) (de : d ≤ e) :
    r.corridor x y (a ⊔ c) (b ⊓ d) + r.corridor x y (a ⊔ d) (b ⊓ e) ≤
      r.corridor x y (a ⊔ c) (b ⊓ e) := by
  have h := r.corridor_split x y (a ⊔ c) (b ⊓ e) d
  rwa [inf_assoc, inf_eq_right.mpr de, sup_assoc,sup_eq_right.mpr cd] at h

theorem corridor_triangle (x y m) (hm : r.gap ((m ⊔ a) ⊓ b) (m ⊓ b ⊔ a) = 0) :
    r.corridor x y a b ≤ r.corridor m x a b + r.corridor m y a b := by
  have h (x y) : r.gap (x ⊓ b) (y ⊔ a) ≤
      r.gap (x ⊓ b) (m ⊔ a) + r.gap (m ⊓ b) (y ⊔ a) := by
    refine (r.gap_chain ..).trans (add_le_add le_rfl ?_)
    refine (r.gap_mono (show x ⊓ b ⊓ (m ⊔ a) ≤ (m ⊔ a) ⊓ b from
      le_inf inf_le_right (inf_le_left.trans inf_le_right)) le_rfl).trans ?_
    exact (r.gap_triangle _ (m ⊓ b ⊔ a) _).trans_eq
      (by rw [hm,zero_add,r.gap_join_drop _ _ le_sup_right])
  unfold corridor
  linarith only [h x y,h y x]

theorem gap_twist [IsModularLattice L] (m a b) :
    r.gap ((m ⊔ a) ⊓ b) (m ⊓ b ⊔ a) =
      r (m ⊓ (a ⊔ b)) + r (m ⊓ (a ⊓ b)) - (r (m ⊓ a) + r (m ⊓ b)) := by
  have e : (m ⊔ a) ⊓ b ⊔ (m ⊓ b ⊔ a) = m ⊓ (a ⊔ b) ⊔ a := by
    rw [← sup_assoc,sup_eq_left.mpr (show m ⊓ b ≤ (m ⊔ a) ⊓ b from inf_le_inf le_sup_left le_rfl),
      inf_sup_assoc_of_le _ le_sup_right, sup_comm b, inf_comm m,
      inf_sup_assoc_of_le _ le_sup_left, inf_comm]
  rw [r.gap_eq,e]
  have i := r.mod (m ⊓ (a ⊔ b)) a
  rw [inf_assoc,inf_eq_right.mpr (show a ≤ a ⊔ b from le_sup_left)] at i
  have j := r.mod (m ⊓ b) a
  rw [inf_assoc,inf_comm b] at j
  linarith only [i,j]

theorem corridor_grade [IsModularLattice L] (x y) (ab : a ≤ b) :
    r.corridor x y a b = r.dist (grCut a b x) (grCut a b y) := by
  have h (x y : L) : r.gap (x ⊓ b) (y ⊔ a) = r.gap (grCut a b x) (grCut a b y) := by
    rw [grCut, r.gap_join_drop _ _ le_grCut, grCut_alt ab, gap, gap,
      inf_comm (y ⊔ a), ← inf_assoc, inf_assoc x b b, inf_idem]
  rw [corridor,h,h,dist]

end OAI.NumberTheory.Langlands.Subrank

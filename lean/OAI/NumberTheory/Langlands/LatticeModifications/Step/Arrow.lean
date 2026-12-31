module

public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Rim
public import OAI.NumberTheory.Langlands.MGL.MatrixGroupBasic

/-!
# Arrow from an oriented panel lane

At a rank-one panel use the standard lane on an up step, the dual lane
on a down step. The first column gives the distinguished line on the
source side (predecessor). A tangent direction fits in the other rows
(`holes`). Composing with the distinguished line gives a line in the
destination lane.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Step
variable {n : ℕ} {E R : Type} (s : Step n E)

def headFin : Fin n := ⟨0,s.rank_pos.trans_le s.rank_le⟩

lemma high_iff_headFin (h : s.rank = 1) (i : Fin n) :
    s.High s.factor i ↔ (i = s.headFin ↔ s.down) := by
  cases d : s.down <;> simp [High, h, d, Fin.ext_iff, headFin]

/-- Row for a tangent coordinate. -/
def hole (j : s.UpperIdx) : Fin n :=
  if s.down then j.2 else j.1

variable {s}

private lemma classify (h : s.rank = 1) (j : s.UpperIdx) :
    s.hole j ≠ s.headFin ∧
    j.1.val = (if s.down then s.headFin else s.hole j) ∧
    j.2.val = (if s.down then s.hole j else s.headFin) := by
  have a := (s.high_iff_headFin h _).mp j.1.prop
  have b := mt (s.high_iff_headFin h _).mpr j.2.prop
  cases d : s.down <;> simp [hole,d] at * <;> exact ⟨by assumption,by assumption⟩


lemma hole_ne (h : s.rank = 1) (j : s.UpperIdx) : s.hole j ≠ s.headFin := (classify h j).1

lemma hole_injective (h : s.rank = 1) : Function.Injective s.hole := by
  intro i j e
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · rw [(classify h i).2.1,(classify h j).2.1,e]
  · rw [(classify h i).2.2,(classify h j).2.2,e]

lemma exists_hole (h : s.rank = 1) {i} (ne : i ≠ s.headFin) : ∃ j, s.hole j = i := by
  cases d : s.down
  · refine ⟨(⟨i,?_⟩, ⟨s.headFin,?_⟩), by simp [hole,d]⟩ <;> simp [s.high_iff_headFin h,ne,d]
  · refine ⟨(⟨s.headFin,?_⟩, ⟨i,?_⟩), by simp [hole,d]⟩ <;> simp [s.high_iff_headFin h,ne,d]

variable (s) [CommRing R]

open Gauge (matrix)
open scoped Matrix

def aim (x : Gauge n E R) : MGL n R :=
  if s.down then MGL.contragredient (x s.factor) else x s.factor

def aimMat : Gauge n E R →* Matrix (Fin n) (Fin n) R where
  toFun x := (s.aim x).val
  map_one' := by simp [aim]
  map_mul' x y := by unfold aim; split <;> simp

lemma aimMat_apply (x : Gauge n E R) i j :
    s.aimMat x i j = if s.down then matrix x⁻¹ s.factor j i else matrix x s.factor i j := by
  change (s.aim _).val _ _ = _
  unfold aim; split <;> rfl


def wing : Matrix (Fin n) s.UpperIdx R :=
  Matrix.of fun i j => if i = s.hole j then 1 else 0

variable {s}

lemma wing_hole (h : s.rank = 1) (i j : s.UpperIdx) :
    s.wing (s.hole i) j = (if i = j then (1:R) else 0) := by
  simp [wing,(hole_injective h).eq_iff]

lemma rim_aim (h : s.rank = 1) (x : Gauge n E R) (i j : s.UpperIdx) :
    s.rim x i j =
      s.aimMat x (s.hole i) (s.hole j) * s.aimMat x⁻¹ s.headFin s.headFin := by
  rw [rim, Matrix.of_apply, aimMat_apply, aimMat_apply, inv_inv,
    (classify h i).2.1,(classify h i).2.2,(classify h j).2.1,(classify h j).2.2]
  split
  · exact mul_comm ..
  · rfl

namespace Edge
variable (h : s.rank = 1) (x : s.Edge (0:R))
include h

lemma aim_zero (i : Fin n) (ne : i ≠ s.headFin) : s.aimMat (src x) i s.headFin = 0 := by
  rw [aimMat_apply]
  cases d : s.down
  · exact x.rim_zero (by simp [s.high_iff_headFin h,d,ne]) (by simp [s.high_iff_headFin h,d])
  · exact (x⁻¹).rim_zero (by simp [s.high_iff_headFin h,d]) (by simp [s.high_iff_headFin h,d,ne])


lemma aim_match (i j : Fin n) (ne : j ≠ s.headFin) :
    s.aimMat (dst x) i j = if i = s.headFin then 0 else s.aimMat (src x) i j := by
  rw [aimMat_apply, aimMat_apply]
  cases d : s.down
  · have a := (s.across_iff_entries.mp x.across s.factor i j).2
    by_cases e : i = s.headFin <;> simpa [s.high_iff_headFin h,d,e,ne] using a.symm
  · have a := (s.across_iff_entries.mp (x⁻¹).across s.factor j i)
    by_cases e : i = s.headFin
    · simpa [s.high_iff_headFin h,d,e,ne] using a.2.symm
    · simpa [s.high_iff_headFin h,d,e,ne] using a.1

def stem : s.Edge (0:R) →* R where
  toFun y := s.aimMat (src y) s.headFin s.headFin
  map_one' := by simp
  map_mul' y z := by
    rw [map_mul, map_mul, Matrix.mul_apply, Finset.sum_eq_single s.headFin]
    · intro i _ ne
      rw [z.aim_zero h _ ne,mul_zero]
    · simp

lemma fly :
    s.aimMat (dst x) * s.wing =
      s.wing * (stem h x • s.rim (src x)) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [wing, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [x.aim_match h _ _ (hole_ne h _)]
  split
  · subst i
    simp [(hole_ne h _).symm]
  · obtain ⟨k,rfl⟩ := exists_hole h ‹_›
    simp [(hole_injective h).eq_iff]

    rw [rim_aim h, ← map_inv]
    change _ = _ * (_ * stem h x⁻¹)
    rw [mul_left_comm, ← map_mul, mul_inv_cancel, map_one, mul_one]

end Edge

lemma aim_upper (h : s.rank = 1) (v : s.UpperIdx → R) i j :
    s.aimMat (s.upper v) i j =
      (1 : Matrix (Fin n) (Fin n) R) i j +
      if j = s.headFin then (s.wing *ᵥ (if s.down then -v else v)) i else 0 := by
  have high := s.high_iff_headFin h
  rcases eq_or_ne j s.headFin with rfl|ne
  · rw [ite_eq_left rfl, aimMat_apply, ← upper_neg, matrix_upper, matrix_upper]
    rcases eq_or_ne i s.headFin with rfl|ne
    · simp [Matrix.mulVec,dotProduct,wing,(hole_ne h _).symm,off]
    obtain ⟨k,rfl⟩ := exists_hole h ne
    have wing' (w : s.UpperIdx → R) : (s.wing *ᵥ w) (s.hole k) = w k := by
      simp [Matrix.mulVec,dotProduct,wing_hole h]
    rw [wing']
    cases d : s.down
    · simpa [d,(classify h k).2.1,(classify h k).2.2,Matrix.one_apply] using off_apply s v k
    · simpa [d,(classify h k).2.1,(classify h k).2.2,Matrix.one_apply,ne,ne.symm]
        using off_apply s (-v) k
  · rw [ite_eq_right ne, add_zero, aimMat_apply, ← upper_neg, matrix_upper,matrix_upper]
    cases d : s.down <;> simp [off,high,d,ne,Matrix.one_apply,eq_comm (a := i) (b := j)]

end OAI.NumberTheory.Langlands.LatticeModifications.Step


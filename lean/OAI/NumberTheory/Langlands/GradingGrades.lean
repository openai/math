module

public import OAI.NumberTheory.Langlands.LimitDepth
public import OAI.NumberTheory.Langlands.ScoreCAT
public import OAI.NumberTheory.Langlands.ConeContraction
import OAI.NumberTheory.Langlands.RankHomGrid

/-!
Macro grading, on L² flags through maps on cuts.
All widths are sequences of physical widths; the vertical flag
is normalized to centered unit width regardless of physical width.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Langlands

variable {I : Type*} {U : UFrame I}

namespace CutSeq

abbrev Flags (X : CutSeq U) := Score2 X.lat

theorem flag_ext (X : CutSeq U) {x y : X.Flags}
    (h : ∀ t, x.ge t = y.ge t) : x = y := by
  ext
  apply h

namespace Map

variable {X Y : CutSeq U} (f : X.Map Y)

def flag : X.Flags → Y.Flags := f.map.mapScore2

theorem ge_flag (x : X.Flags) (t : ℝ) : (f.flag x).ge t = f.map (x.ge t) := rfl

@[simp] theorem flag_zero : f.flag 0 = 0 := f.map.mapScore2_zero

theorem contraction : ConeContraction f.flag where
  dist_le x y := by
    simpa only [map_scale, Real.sqrt_one, one_mul] using! f.map.dist_le x y
  map_dilate t x := by
    rw [Score2.dilate_eq, Score2.dilate_eq]
    exact f.map.mapScore2_scale x t

theorem radius (x : X.Flags) : dist (f.flag x) 0 = dist x 0 := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [← pairing_self, ← pairing_self, Score2.pairing_eq, Score2.pairing_eq]
  simpa only [map_scale, one_mul] using! f.map.pair_self x

theorem pairing_le (x y : X.Flags) : pairing x y ≤ pairing (f.flag x) (f.flag y) :=
  f.contraction.pairing_le (f.radius y) x


theorem isometry (hf : f.IsHom) : Isometry f.flag := by
  refine Isometry.of_dist_eq (fun x y => ?_)
  simpa only [hom_scale, Real.sqrt_one, one_mul] using! (f.hom hf).d2_mapScore x y

theorem pairing_eq (hf : f.IsHom) (x y : X.Flags) :
    pairing (f.flag x) (f.flag y) = pairing x y :=
  (f.isometry hf).pairing f.flag_zero x y

end Map

section

variable (X : CutSeq U) (B C : Batch U)

def repeatFlag : X.Flags → (X.power B).Flags :=
  (X.diagMap B).flag

theorem ge_repeatFlag (x : X.Flags) (t : ℝ) :
    (X.repeatFlag B x).ge t = X.repeatHom B (x.ge t) := rfl

theorem isometry_repeatFlag : Isometry (X.repeatFlag B) :=
  (X.diagMap B).isometry (X.isHom_diagMap B)

@[simp] theorem repeatFlag_zero : X.repeatFlag B 0 = 0 :=
  (X.diagMap B).flag_zero

theorem pairing_repeatFlag (x y : X.Flags) :
    pairing (X.repeatFlag B x) (X.repeatFlag B y) = pairing x y :=
  (X.diagMap B).pairing_eq (X.isHom_diagMap B) x y

theorem Map.power_flag_repeat {X Y : CutSeq U} (f : X.Map Y) (x : X.Flags) :
    (f.power B).flag (X.repeatFlag B x) = Y.repeatFlag B (f.flag x) :=
  (Y.power B).flag_ext fun _ => f.power_map_repeat B _

theorem swap_flag_repeat (x : (X.power B).Flags) :
    (X.swapMap B C).flag ((X.power B).repeatFlag C x) =
      ((X.diagMap C).power B).flag x :=
  ((X.power C).power B).flag_ext fun _ => X.swapMap_repeat B C _


theorem swap_flag_diag (x : (X.power C).Flags) :
    (X.swapMap B C).flag (((X.diagMap B).power C).flag x) =
      (X.power C).repeatFlag B x :=
  ((X.power C).power B).flag_ext fun _ => X.swapMap_power_diag B C _

end

end CutSeq

variable {w v u : I → PosReal}

theorem CutSeq.split_flag_repeat (X : CutSeq U)
    (D : WidthDiv U w v) (E : WidthDiv U v u) (K : WidthDiv U w u) (x : X.Flags) :
    (X.splitMap D E K).flag (X.repeatFlag K.batch x) =
      (X.power E.batch).repeatFlag D.batch (X.repeatFlag E.batch x) :=
  ((X.power E.batch).power D.batch).flag_ext fun _ => X.split_repeat D E K _

namespace GradeSeq

variable (X : GradeSeq U)

def vertical (w : I → PosReal) : (X.win w).Flags := (X.unitDepth w).flag

theorem ge_vertical (w : I → PosReal) (t : ℝ) :
    (X.vertical w).ge t = (X.unitDepth w).pref (1/2 - t) := rfl

theorem pairing_vertical (w : I → PosReal) :
    pairing (X.vertical w) (X.vertical w) = (X.win w).mass / 12 := by
  rw [Score2.pairing_eq]
  exact (X.unitDepth w).pair_self

variable (D : WidthDiv U w v)

def grade : (X.win w).Flags → ((X.win v).power D.batch).Flags :=
  (X.gradeMap D).flag

theorem ge_grade (x : (X.win w).Flags) (t : ℝ) :
    (X.grade D x).ge t = X.gradeMono D (x.ge t) := rfl

theorem contraction_grade : ConeContraction (X.grade D) :=
  (X.gradeMap D).contraction


theorem radius_grade (x : (X.win w).Flags) : dist (X.grade D x) 0 = dist x 0 :=
  (X.gradeMap D).radius x

theorem le_pairing_grade (x y : (X.win w).Flags) :
    pairing x y ≤ pairing (X.grade D x) (X.grade D y) :=
  (X.gradeMap D).pairing_le x y

theorem split_flag_grade (E : WidthDiv U v u) (K : WidthDiv U w u) (x : (X.win w).Flags) :
    ((X.win u).splitMap D E K).flag (X.grade K x) =
      ((X.gradeMap E).power D.batch).flag (X.grade D x) :=
  (((X.win u).power E.batch).power D.batch).flag_ext fun _ => X.split_grade D E K _

def Grades (x : (X.win w).Flags) (y : (X.win v).Flags) : Prop :=
  X.grade D x = (X.win v).repeatFlag D.batch y

theorem grades_iff (x : (X.win w).Flags) (y : (X.win v).Flags) :
    X.Grades D x y ↔ ∀ t, X.gradeMono D (x.ge t) =
      (X.win v).repeatHom D.batch (y.ge t) := by
  simp only [Grades, ← ge_grade, ← CutSeq.ge_repeatFlag]
  exact ⟨fun h => by rw [h]; intros; rfl, ((X.win v).power D.batch).flag_ext⟩

theorem grades_zero : X.Grades D 0 0 :=
  (X.contraction_grade D).map_zero.trans ((X.win v).repeatFlag_zero _).symm

theorem grades_refl (x : (X.win w).Flags) : X.Grades (.refl U w) x x :=
  (X.grades_iff _ x x).2 fun _ => X.gradeMono_refl w _


namespace Grades

variable {X D} {x x' : (X.win w).Flags} {y y' : (X.win v).Flags}
  {z : (X.win u).Flags}

theorem eq (h : X.Grades D x y) :
    X.grade D x = (X.win v).repeatFlag D.batch y := h

theorem radius (h : X.Grades D x y) : dist y 0 = dist x 0 := by
  rw [← ((X.win v).isometry_repeatFlag D.batch).dist_eq, ← h.eq,
    CutSeq.repeatFlag_zero, radius_grade]

theorem pairing_le (h : X.Grades D x y) (h' : X.Grades D x' y') :
    pairing x x' ≤ pairing y y' := by
  rw [← (X.win v).pairing_repeatFlag D.batch, ← h.eq, ← h'.eq]
  exact X.le_pairing_grade D x x'

theorem dilate (h : X.Grades D x y) (t : ℝ) :
    X.Grades D (dilate t x) (dilate t y) := by
  rw [Grades, (X.contraction_grade D).map_dilate, h.eq,
    ((X.win v).isometry_repeatFlag D.batch).dilate ((X.win v).repeatFlag_zero _)]

theorem coneAdd (h : X.Grades D x y) (h' : X.Grades D x' y') (hp : pairing y y' = pairing x x') :
    X.Grades D (coneAdd x x') (coneAdd y y') := by
  have hp' : pairing (X.grade D x) (X.grade D x') = pairing x x' := by
    rw [h.eq, h'.eq, CutSeq.pairing_repeatFlag, hp]
  rw [Grades, (X.contraction_grade D).map_coneAdd (X.radius_grade D x') hp',
    h.eq, h'.eq, ((X.win v).isometry_repeatFlag D.batch).coneAdd ((X.win v).repeatFlag_zero _)]


theorem chain (h : X.Grades D x y) (E : WidthDiv U v u) (K : WidthDiv U w u) :
    X.Grades K x z ↔ X.Grades E y z := by
  have hs := (((X.win u).splitMap D E K).isometry
    ((X.win u).isHom_splitMap D E K)).injective
  rw [Grades, ← hs.eq_iff, split_flag_grade, CutSeq.split_flag_repeat, h.eq,
    CutSeq.Map.power_flag_repeat,
    (((X.win u).power E.batch).isometry_repeatFlag D.batch).injective.eq_iff]
  rfl

theorem trans {E : WidthDiv U v u} (h : X.Grades D x y) (h' : X.Grades E y z)
    (K : WidthDiv U w u) : X.Grades K x z :=
  (h.chain E K).mpr h'

theorem change (h : X.Grades D x y) (D' : WidthDiv U w v) : X.Grades D' x y :=
  h.trans (X.grades_refl y) D'

end Grades

/-- Pairing through grade testing against repeated flags. -/
def test (z : (X.win w).Flags) (y : (X.win v).Flags) : ℝ :=
  pairing (X.grade D z) ((X.win v).repeatFlag D.batch y)

theorem test_refl (x y : (X.win w).Flags) :
    X.test (.refl U w) x y = pairing x y := by
  rw [test, (X.grades_refl x).eq, CutSeq.pairing_repeatFlag]

theorem test_vertical (h : D.Long) (z : (X.win w).Flags) : X.test D z (X.vertical v) = 0 := by
  rw [test, pairing_comm, Score2.pairing_eq]
  exact ((X.unitDepth v).post ((X.win v).repeatHom D.batch).toRankMono).pair_eq_zero _
    (fun _ => X.flat_grade h _)


variable {X}

theorem Grades.le_test {D} {x : (X.win w).Flags} {y : (X.win v).Flags}
    (h : X.Grades D x y) (z : (X.win w).Flags) : pairing z x ≤ X.test D z y := by
  rw [test, ← h.eq]
  exact X.le_pairing_grade D z x

section

variable {E : WidthDiv U v u} (K : WidthDiv U w u)
  {x : (X.win v).Flags} {y : (X.win u).Flags}

theorem Grades.test_eq (h : X.Grades E x y) (z : (X.win w).Flags) :
    X.test K z y = pairing (((X.gradeMap E).power D.batch).flag (X.grade D z))
      (((X.gradeMap E).power D.batch).flag ((X.win v).repeatFlag D.batch x)) := by
  rw [test, ← ((X.win u).splitMap D E K).pairing_eq ((X.win u).isHom_splitMap D E K),
    split_flag_grade, CutSeq.split_flag_repeat, ← h.eq, CutSeq.Map.power_flag_repeat]
  rfl

theorem Grades.test_le (h : X.Grades E x y) (z : (X.win w).Flags) :
    X.test D z x ≤ X.test K z y := by
  rw [h.test_eq D K]
  exact CutSeq.Map.pairing_le _ _ _

/-- In successive long grades, the second test dominates the first testing
against a flag whose vertical shift has been discarded. -/
theorem Grades.test_vertical_le (h : X.Grades E x y) (hd : D.Long) (he : E.Long)
    (z : (X.win w).Flags) (a : ℝ) :
    X.test D z (Langlands.coneAdd (Langlands.dilate a (X.vertical v)) x) ≤ X.test K z y := by
  rcases le_or_gt a 0 with ha|ha
  · rw [← dilate_clamp, max_eq_right ha]
    simpa using h.test_le D K z
  let V := (X.win v).repeatFlag D.batch (X.vertical v)
  let Y := (X.win v).repeatFlag D.batch x
  let Z := X.grade D z
  let f := ((X.gradeMap E).power D.batch).map
  have iso := (X.win v).isometry_repeatFlag D.batch
  have zero := (X.win v).repeatFlag_zero D.batch
  rw [h.test_eq D K, test, iso.coneAdd zero, iso.dilate zero,
    Score2.pairing_eq, Score2.pairing_eq, Score2.coneAdd_eq, Score2.dilate_eq]
  refine f.drop_pair rfl V Y Z (fun s => ?_) (fun s => ?_) ?_ ha
  · exact (X.gradeMap E).power_inf D.batch _ (X.grade_inf_pref E · _)
  · unfold f V
    rw [CutSeq.ge_repeatFlag, CutSeq.Map.power_map_repeat, ge_vertical]
    exact ((X.win u).power E.batch).repeat_distrib D.batch _ (X.grade_pref_distrib he _)
  · rw [← Score2.pairing_eq, pairing_comm]
    exact X.test_vertical D hd z

end

theorem test_change (X : GradeSeq U) (D D' : WidthDiv U w v)
    (z : (X.win w).Flags) (x : (X.win v).Flags) :
    X.test D z x = X.test D' z x :=
  ((X.grades_refl x).test_le D D' z).antisymm ((X.grades_refl x).test_le D' D z)


variable {Y : GradeSeq U}
namespace Hom

variable (H : X.Hom Y)

def copyFlag (w : I → PosReal) : (X.win w).Flags → (Y.win w).Flags :=
  (H.copyMap w).flag

theorem ge_copyFlag (x : (X.win w).Flags) (t : ℝ) :
    (H.copyFlag w x).ge t = H.copyHom w (x.ge t) := rfl

theorem isometry_copyFlag (w : I → PosReal) : Isometry (H.copyFlag w) :=
  (H.copyMap w).isometry (H.isHom_copyMap w)

@[simp] theorem copyFlag_zero (w : I → PosReal) : H.copyFlag w 0 = 0 :=
  (H.copyMap w).flag_zero

theorem pairing_copyFlag (x x' : (X.win w).Flags) :
    pairing (H.copyFlag w x) (H.copyFlag w x') = pairing x x' :=
  (H.copyMap w).pairing_eq (H.isHom_copyMap w) x x'

theorem copyFlag_vertical (w : I → PosReal) :
    H.copyFlag w (X.vertical w) = Y.vertical w :=
  (Y.win w).flag_ext fun _ => H.copy_pref w _

theorem grade_copyFlag (x : (X.win w).Flags) :
    Y.grade D (H.copyFlag w x) = ((H.copyMap v).power D.batch).flag (X.grade D x) :=
  ((Y.win v).power D.batch).flag_ext fun _ => H.grade_copy D _

theorem grades_copyFlag_iff (x : (X.win w).Flags) (y : (X.win v).Flags) :
    Y.Grades D (H.copyFlag w x) (H.copyFlag v y) ↔ X.Grades D x y := by
  rw [Grades, H.grade_copyFlag, copyFlag, ← CutSeq.Map.power_flag_repeat,
    (CutSeq.Map.isometry _ ((H.isHom_copyMap v).power D.batch)).injective.eq_iff]
  rfl

end Hom


theorem Grades.copy {D : WidthDiv U w v} {x : (X.win w).Flags} {y : (X.win v).Flags}
    (h : X.Grades D x y) (H : X.Hom Y) :
    Y.Grades D (H.copyFlag w x) (H.copyFlag v y) :=
  (H.grades_copyFlag_iff D x y).mpr h

namespace Patch

variable {H : X.Hom Y} {B : Batch U} (P : Patch H B)

open Classical in
/-- Assembly map, junk if not Full. -/
def assembleFlag (w : I → PosReal) : ((X.win w).power B).Flags → (Y.win w).Flags :=
  if h : P.Full w then (P.assembleMap h).flag else fun _ => 0

theorem assembleFlag_eq (h : P.Full w) : P.assembleFlag w = (P.assembleMap h).flag := by
  rw [assembleFlag, dite_eq_left h]

theorem ge_assembleFlag (h : P.Full w) (x : ((X.win w).power B).Flags) (t : ℝ) :
    (P.assembleFlag w x).ge t = P.assembleHom h (x.ge t) := by
  rw [P.assembleFlag_eq h]
  rfl

theorem isometry_assembleFlag (h : P.Full w) : Isometry (P.assembleFlag w) := by
  rw [P.assembleFlag_eq h]
  exact (P.assembleMap h).isometry (P.isHom_assembleMap h)

theorem assembleFlag_zero (h : P.Full w) : P.assembleFlag w 0 = 0 := by
  rw [P.assembleFlag_eq h, CutSeq.Map.flag_zero]

theorem pairing_assembleFlag (h : P.Full w) (x y : ((X.win w).power B).Flags) :
    pairing (P.assembleFlag w x) (P.assembleFlag w y) = pairing x y :=
  (P.isometry_assembleFlag h).pairing (P.assembleFlag_zero h) x y


theorem assembleFlag_repeat (h : P.Full w) (x : (X.win w).Flags) :
    P.assembleFlag w ((X.win w).repeatFlag B x) = H.copyFlag w x := by
  rw [P.assembleFlag_eq h]
  exact (Y.win w).flag_ext fun _ => P.assemble_repeat h _

theorem grade_assembleFlag (hw : P.Full w) (hv : P.Full v) (x : ((X.win w).power B).Flags) :
    Y.grade D (P.assembleFlag w x) =
      ((P.assembleMap hv).power D.batch).flag
        (((X.win v).swapMap D.batch B).flag (((X.gradeMap D).power B).flag x)) := by
  rw [P.assembleFlag_eq hw]
  exact ((Y.win v).power D.batch).flag_ext fun _ => P.grade_assemble D hw hv _

theorem grades_assembleFlag (hw : P.Full w) (hv : P.Full v)
    {x : ((X.win w).power B).Flags} {y : ((X.win v).power B).Flags}
    (h : ((X.gradeMap D).power B).flag x =
      (((X.win v).diagMap D.batch).power B).flag y) :
    Y.Grades D (P.assembleFlag w x) (P.assembleFlag v y) := by
  rw [Grades, P.grade_assembleFlag D hw hv, h, CutSeq.swap_flag_diag,
    CutSeq.Map.power_flag_repeat, P.assembleFlag_eq hv]

end Patch
end OAI.NumberTheory.Langlands.GradeSeq

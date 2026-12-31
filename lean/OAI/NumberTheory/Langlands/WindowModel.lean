module

public import OAI.NumberTheory.Langlands.LMSBlock
public import OAI.NumberTheory.Langlands.LMS.GradingDefs
public import OAI.NumberTheory.Langlands.AbelLength
public import OAI.NumberTheory.Langlands.QLinear.QLinear
public import OAI.NumberTheory.Langlands.LMS.SceneAPI
public import OAI.NumberTheory.Langlands.Arrows.Scene.Windows
import OAI.NumberTheory.Langlands.BlockView
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Window representation on a whole grade

In particular, for P1 realization `Q:recover`: unconditional laws asking
for any inclusion valid on rational subspaces follow *by representation*.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands
open scoped Ac

variable {C : Ac.{0}} [Tensor C] [Rows C] {g : Rows.Grade C}

@[expose] public section

lemma Row.same_grade {A B : Row C} (ha : A.grade = g) (hb : B.grade = g) :
    A.Same B := ha.trans hb.symm

def Row.Iso.block {A B : Row C} (ha : A.grade = g) (hb : B.grade = g) (e : A.Iso B) :
    IsoA (A.block ha) (B.block hb) :=
  ⟨e.hom, e.inv, e.hom_inv, e.inv_hom⟩

/-- Additive representation of a whole grade in a concrete measured
abelian category. In particular postcompose with underlying rational
vector space in the Q-linear case (`AbelRat`). Order and predicates
are read on those same underlying sets. -/
structure LMS.WindowModel (S : LMS C) (g : Rows.Grade C) (a b : ℝ) where
  D : Ac.{0}
  [abel : Abel D]
  [measured : Measured D]
  qLinear : QLinear (Rows.block g) → QLinear D
  F : AF (Rows.block g) D
  read (A : Row C) (ha : A.grade = g) : Sb (F (A.block ha)) ↪o S A
  range_read (A ha) : Set.range (read A ha) = Set.Icc (shift 0 a) (shift 0 b)
  read_iso {A B} (ha hb) (e : A.Iso B) (u) :
    read B hb ((F.map (e.block ha hb).hom).push u) = S.act e (read A ha u)
  read_prod {A B : Row C} (ha : A.grade = g) (hb : B.grade = g) (u v) :
    read (Row.same_grade ha hb).sum ha
        ((F.bipIso (A.block ha) (B.block hb)).inv.push (u.prod v)) =
      S.sum (Row.same_grade ha hb) (read A ha u) (read B hb v)
  read_fst {A B : Row C} (ha : A.grade = g) (hb : B.grade = g)
      (u : Sb (F (bip (A.block ha) (B.block hb)))) :
    read A ha ((F.map bip.fst).push u) =
      S.proj (Row.same_grade ha hb) (read (Row.same_grade ha hb).sum ha u)

attribute [instance] LMS.WindowModel.abel LMS.WindowModel.measured

end

open Arrows

/-! Transfer Q-linearity up subquotients by measured length. -/
section
variable {K : Ac.{0}} {T : Scene K}

public theorem Arrows.Scene.Windows.qLinear [QLinear K] (w : T.Windows) : QLinear w.D where
  isIso_nsmul_aid Y n h := by
    obtain ⟨X, a, b, -, Z, i, p, hi, hp⟩ := w.dense Y
    let F := w.win.seq (Win.eval _ a b)
    have hu : (n • aid (w.win X a b)).IsIso := by
      have he : F.map (n • aid X) = n • F.map (aid X) := map_nsmul (F.mapHom X X) _ _
      rw [AF.map_aid] at he
      exact he ▸ F.map_isIso (QLinear.isIso_nsmul_aid X n h)
    have nat {Y Z : w.D} (g : Mor Y Z) :
        (n • aid Y) ≫ₐ g = g ≫ₐ (n • aid Z) := calc
      _ = n • (aid Y ≫ₐ g) := map_nsmul (Mor.postHom g) _ _
      _ = n • (g ≫ₐ aid Z) := by simp
      _ = _ := (map_nsmul (Mor.preHom g) _ _).symm
    have hz : (n • aid Z).Epic :=
      (len_faithful _).epic_of_rk ((len _).rk_monic
        (Mor.Monic.of_seq (g := i) (by rw [nat]; exact hi.seq hu.monic)))
    have hy : (n • aid Y).Epic :=
      Mor.Epic.of_seq (f := p) (by rw [← nat]; exact hz.seq hp)
    exact ((len_faithful _).monic_of_rk ((len _).rk_epic hy)).isIso hy

end
section

open Rows
variable {A B : Row C} (ha : A.grade = g) (hb : B.grade = g)

private theorem frame_ext {X : block g} {i j : (blockView g).Frame X A}
    (h : i.iso.hom = j.iso.hom) : i = j := by
  cases i; cases j; congr 1; exact IsoA.ext h

private theorem sum_blockFrame :
    (A.blockFrame ha).sum (B.blockFrame hb) = (Row.same_grade ha hb).sum.blockFrame ha := by
  apply frame_ext
  change bip.map (aid A.obj) (aid B.obj) ≫ₐ bip.desc bip.inl bip.inr = aid (bip A.obj B.obj)
  simp

private theorem mapIso_blockFrame (e : A.Iso B) :
    (A.blockFrame ha).mapIso (B.blockFrame hb) (e.block ha hb) = e :=
  Row.Iso.ext (Row.blockFrame_map ..)

end

namespace LMS

public theorem exists_windowModel_aux [SceneTheory] [Scene.WindowTheorem]
    (S : LMS C) (g : Rows.Grade C) {a b : ℝ} (h : a ≤ b) :
    Nonempty (S.WindowModel g a b) := by
  obtain ⟨T, ⟨j⟩⟩ := SceneTheory.exists_bridge S (Rows.blockView g)
  obtain ⟨w⟩ := Scene.WindowTheorem.realize T
  let F := w.win.seq (Win.eval _ a b)
  let l := w.lens a b
  let read (A : Row C) (ha : A.grade = g) : Sb (F (A.block ha)) ↪o S A := {
    toFun := fun u => (j.pack (A.blockFrame ha)).symm (l.read u)
    inj' := fun _ _ eq => l.read_injective ((j.pack _).symm.injective eq)
    map_rel_iff' := (j.pack _).symm.le_iff_le.trans l.read_le_read
  }
  have pack (A : Row C) (ha : A.grade = g) (u) :
      j.pack (A.blockFrame ha) (read A ha u) = l.read u :=
    OrderIso.apply_symm_apply _ _
  refine ⟨{
    D := w.D
    qLinear := fun _ => w.qLinear
    F := F
    read := read
    range_read := ?_
    read_iso := ?_
    read_prod := ?_
    read_fst := ?_
  }⟩
  · intro A ha
    ext x
    have eq : x ∈ Set.range (read A ha) ↔
        j.pack (A.blockFrame ha) x ∈ Set.range ((w.lens a b).read) := by
      simp only [Set.mem_range]
      exact exists_congr (fun u => ((j.pack _).injective.eq_iff).symm.trans
        (by rw [pack]))
    let i := A.blockFrame ha
    rw [eq, w.range_read, max_eq_right h, Set.mem_Icc, Set.mem_Icc]
    conv_rhs =>
      rw [← (j.pack i).le_iff_le (x := x), ← (j.pack i).le_iff_le (y := x),
        j.pack_shift, j.pack_shift, j.pack_zero]
    rfl
  · intro A B ha hb e u
    apply (j.pack (B.blockFrame hb)).injective
    have he := j.pack_act (A.blockFrame ha) (B.blockFrame hb) (e.block ha hb) (read A ha u)
    rw [mapIso_blockFrame] at he
    rw [pack, he, pack]
    exact l.read_tr ..
  · intro A B ha hb u v
    apply (j.pack ((Row.same_grade ha hb).sum.blockFrame ha)).injective
    have he := j.pack_sum (A.blockFrame ha) (B.blockFrame hb) (read A ha u) (read B hb v)
    rw [sum_blockFrame, pack, pack] at he
    rw [pack]
    exact (l.read_prod ..).trans he.symm
  · intro A B ha hb u
    apply (j.pack (A.blockFrame ha)).injective
    have he := j.pack_proj (A.blockFrame ha) (B.blockFrame hb)
      (read (Row.same_grade ha hb).sum ha u)
    rw [sum_blockFrame, pack] at he
    rw [pack]
    exact (l.read_fst ..).trans he.symm

end LMS
end OAI.NumberTheory.Langlands

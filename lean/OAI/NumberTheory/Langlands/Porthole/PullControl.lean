module

public import OAI.NumberTheory.Langlands.TensorPP.Controller
public import OAI.NumberTheory.Langlands.Porthole.Core
import OAI.NumberTheory.Langlands.AcReassociation
public import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomBasic
import OAI.NumberTheory.Langlands.AF.AFGraph
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
Storage control under change of wires. No Stock hypotheses.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Porthole

open scoped Ac

universe u
variable {K C : Ac.{u}} [Tensor K] [Abel C] [Measured C] {F : AF K C}
  {L : Ac.{u}} [Tensor L] (w : Porthole F) {S : Store}
  (T : TFun L K)

omit [Abel C] [Measured C] in
private theorem cross (X Y : L) :
    F.map (T.mul X Y).hom ≫ₐ (T.toAF.seq F).map (tBraid X Y).hom =
      F.map (tBraid (T X) (T Y)).hom ≫ₐ F.map (T.mul Y X).hom := by
  simpa only [F.map_seq] using! congrArg F.map (T.braid X Y)

theorem pullControl_wl (X : L) {Y Y'} (g : Mor (F (T Y)) (F (T Y'))) :
    w.active.wl (T X) g ≫ₐ F.map (T.mul X Y').hom =
      F.map (T.mul X Y).hom ≫ₐ (w.pull T).active.wl X g := by
  apply ((T.toAF.seq F).map_isIso (tBraid X Y').hom_isIso).cancel_right.mp
  rw [Mor.seq_assoc,cross,raₐ% w.active.wl_braid,w.pull_wr,
    Mor.seq_assoc, Active.wl_braid, raₐ% cross]

private theorem push_pull (X : L) {Y Y'} (g : Mor (F (T Y)) (F (T Y'))) (p : Sb (F (T X))) :
    ((w.pull T).active.wl X g).push ((w.pull T).cyl Y p) =
      (F.map (T.mul X Y').hom).push ((w.active.wl (T X) g).push (w.cyl (T Y) p)) := by
  rw [pull_cyl, ← Mor.seq_push, ← pullControl_wl, Mor.seq_push]

private theorem push_unit {X : K} (p : Sb (F X)) {Y Y'} (i : IsoA Y Y') :
    (w.active.wl X (F.map i.hom)).push (w.cyl Y p) = w.cyl Y' p := by
  rw [w.active.wl_passive]
  exact w.ten.cyl_iso i (w.tag p)

variable (D : w.ten.Controller S)

/-- Changing wires acts by restriction on moving cuts. -/
abbrev pullRun (m : S.Move) :
    (T.toAF.seq F).pp.Hom (T.toAF.seq F).pp :=
  (D.run m).pull T.toAF

theorem pullRun_mapWire (m : S.Move) {X Y : L} (f : Mor (F (T X)) (F (T Y))) :
    (w.pullRun T D m).mapWire f = (D.run m).mapWire f := by
  apply (T.toAF.seq F).graphSb_inj.mp
  rw [← RawPP.Hom.wireSb_graph]
  exact (D.run m).wireSb_graph_seq T.toAF f

def pullControl : (w.pull T).ten.Controller S where
  run := w.pullRun T D
  one p := D.one p
  mul m n {X} p := D.mul m n p
  compat m Y X p := by
    change (D.run m).wireSb (X := T (X ⊗ₒ Y)) ((w.pull T).cyl Y p) =
      (w.pull T).cyl Y ((D.run m).wireSb (X := T X) p)
    rw [w.pull_cyl,w.pull_cyl,(D.run m).wireSb_map_push]
    exact congrArg _ (D.run_cylSb m p (T Y))
  tiny p := D.tiny p
  disjoint {m n} hd {X Y Y'} p g := by
    rw [w.pullRun_mapWire]
    change ((w.pull T).active.wl X _).push ((w.pull T).cyl Y _) ≤ (w.pull T).cyl Y' _
    rw [push_pull,w.pull_cyl T Y']
    exact Mor.push_mono _ (D.disjoint hd (X := T X) (Y := T Y) (Y' := T Y') p g)
  inner {r} ht {m} hm := by
    obtain ⟨u,sm,eq⟩ := D.inner ht hm
    refine ⟨(F.iso T.unit.symm).trans (u.trans (F.iso T.unit)), ?_, ?_⟩
    · intro j k h
      rw [w.pullRun_mapWire,w.pullRun_mapWire]
      change (D.run j).mapWire (F.map T.unit.symm.hom ≫ₐ u.hom ≫ₐ F.map T.unit.hom) =
        (D.run k).mapWire (F.map T.unit.symm.hom ≫ₐ u.hom ≫ₐ F.map T.unit.hom)
      simp only [RawPP.Hom.mapWire_seq,RawPP.Hom.mapWire_map,sm h]
    · intro X p
      change ((w.pull T).active.wl X
        (F.map T.unit.symm.hom ≫ₐ u.hom ≫ₐ F.map T.unit.hom)).push ((w.pull T).cyl _ p) =
        (w.pull T).cyl _ ((D.run m).wireSb p)
      specialize eq (X := T X) p
      change (w.active.wl _ _).push (w.cyl _ p) = w.cyl _ ((D.run m).wireSb p) at eq
      rw [push_pull,w.pull_cyl,w.active.wl_seq,w.active.wl_seq,Mor.seq_push,push_unit,
          Mor.seq_push,eq,push_unit]

theorem pullControl_move (m : S.Move) {X Y : L} (f : Mor (F (T X)) (F (T Y))) :
    (w.pullControl T D).stored.move m f = D.stored.move m f :=
  w.pullRun_mapWire T D m f

end OAI.NumberTheory.Langlands.Porthole

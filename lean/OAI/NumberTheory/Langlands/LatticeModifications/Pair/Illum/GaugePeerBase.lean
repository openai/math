module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.GaugePeerPath

/-! # Reading a zigzag -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT PIT.Upper
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {f : Starlight} {F : Face} {m : f.records I} {c : Seal.Mode}
local notation "X" => f.bare U F m c

namespace Focus
variable [Db.Law] {O : Objective (f.years I) U F m} (g : Focus O)
variable {p q r : O.Token} (e : O.test.gen.obj p ≅ O.test.gen.obj q)

lemma adj_symm (b) :
    ((g.adj e.symm).app b).hom = ((g.adj e).app b).inv := rfl

lemma adj_trans (e' : O.test.gen.obj q ≅ O.test.gen.obj r) (b) :
    ((g.adj (e ≪≫ e')).app b).hom =
      ((g.adj e).app b).hom ≫ₐ ((g.adj e').app b).hom := by
  let v := (underlying _ _).obj (g.gauge.look.h.obj b)
  change g.gauge.Y.H0.map (v.map (e.hom ≫ e'.hom)) =
    g.gauge.Y.H0.map (v.map e.hom) ≫ₐ _
  rw [Functor.map_comp]
  exact g.gauge.Y.H0.map_seq _ _

end Focus

namespace Routed

variable {cheap : Addr I → Prop} {w : Qty} {i j : (f.bare U F m c).all.Eye}
  {δ : IsoA i.raw j.raw} {e : imageAt i.p ≅ imageAt j.p}

lemma swing (h : Routed cheap w i j δ e) : Swing w i j δ := by
  induction h with
  | @edge i j δ e u v _ _ _ _ d f =>
    refine .edge u v ⟨_,?_,d⟩
    rw [← f]
    infer_instance
  | symm _ h => exact h.symm
  | trans _ _ h t => exact h.trans t

lemma base [Db.Law] (g : StarFinder f U F m c)
    (h : Routed cheap w i j δ e) :
    ((g.focus.adj e).app (X).seed).hom ≫ₐ (g.snap j).hom = (g.snap i).hom ≫ₐ δ.hom := by
  induction h with
  | @edge i j δ e _ _ _ _ _ _ d f =>
    rw [← g.focus.observe _ _ f.symm,d]
    exact g.ready.beam (X).root _ i.live j.live
  | @symm i j δ e _ h =>
    apply ((g.focus.adj e).app _).hom_isIso.cancel_left.mp
    rw [Focus.adj_symm,IsoA.hom_inv_seq, ← Mor.seq_assoc,h,Mor.seq_assoc,
      show δ.symm.hom = δ.inv from rfl,δ.hom_inv,Mor.seq_aid]
  | trans _ _ h t =>
    rw [Focus.adj_trans,Mor.seq_assoc,t,← Mor.seq_assoc,h,Mor.seq_assoc]
    rfl

end Routed

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

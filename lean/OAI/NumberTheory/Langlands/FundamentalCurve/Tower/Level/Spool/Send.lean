module

public import OAI.NumberTheory.Langlands.TrailOps
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool.Scores
public import OAI.NumberTheory.Langlands.ResolutionArrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.WatchBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic

/-!
# Depth of sent arrows
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool

public section
open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
variable (X Y : L.Spool)

@[expose] section

/-- Realization in ambient arithmetic. -/
abbrev ambient := (L.horiz false).realize.bundle X.h
abbrev shadow := B.R.ofNG X.tag

/-- Comparison with the tag, on bundle objects after realization. -/
def traceIso : IsoA X.ambient.obj X.shadow.obj :=
  let m := (L.horiz false).realize
  (m.c.iso (L.H.obj.iso X.link)).trans (m.ciso X.tag)

def traceGen : IsoA X.ambient.gen X.shadow.gen := X.ambient.mapIso X.shadow X.traceIso

end

lemma trace_hom : X.traceGen.hom =
    (L.horiz false).realize.g.map X.e.hom ≫ₐ ((L.horiz false).realize.giso X.tag).hom := by
  let m := (L.horiz false).realize
  let i := L.H.obj.iso X.link
  change X.ambient.map X.shadow (m.c.map i.hom ≫ₐ (m.ciso X.tag).hom) = _
  rw [Bundle.map_seq _ (m.bundle (L.wire X.tag)), m.bundle_map]
  rfl

lemma trace_send (f) :
    (L.horiz false).realize.g.map f ≫ₐ Y.traceGen.hom =
      X.traceGen.hom ≫ₐ B.R.ng.map (X.send Y f) := by
  let m := (L.horiz false).realize
  rw [X.trace_hom,Y.trace_hom]
  change _ = (m.g.map X.e.hom ≫ₐ (m.giso X.tag).hom) ≫ₐ (m.giso X.tag).inv ≫ₐ
    m.g.map (X.e.inv ≫ₐ f ≫ₐ Y.e.hom) ≫ₐ (m.giso Y.tag).hom
  rw [Mor.seq_assoc,(m.giso X.tag).hom_inv_seq,
    ← Mor.seq_assoc (m.g.map X.e.hom),← m.g.map_seq,X.e.hom_inv_seq,m.g.map_seq,Mor.seq_assoc]

variable [SecondCountableTopology T.K]

lemma depth_send [Spot B.R] (f) (x : L.CompactPt) :
    L.wires.score.depth x.pt (X.send Y f) = x.depth X.h Y.h f := by
  change L.arrowDepth _ _ = _
  rw [arrowDepth,dite_eq_left x.compact]
  exact (x.eval.depth_square X.traceIso Y.traceIso (X.trace_send Y f)).symm

lemma strictAt_send [L.CoreScores] (f) (x : L.Pt) :
    L.wires.score.StrictAt x (X.send Y f) ↔ X.h.StrictAt Y.h x.toPoint f := by
  apply (L.strictAt_liftArrow (X.encode Y f) x).trans
  have both (Z : L.Spool) : Z.h.StrictAt (L.wire Z.tag) x.toPoint Z.e.hom ∧
      (L.wire Z.tag).StrictAt Z.h x.toPoint Z.e.inv :=
    ⟨x.toPoint.probe.strictAt ⟨Z.link.hom,rfl⟩,x.toPoint.probe.strictAt ⟨Z.link.inv,rfl⟩⟩
  constructor
  · intro h
    rw [← X.decode_encode Y f]
    exact (both X).1.seq x.toPoint.probe (h.seq x.toPoint.probe (both Y).2)
  · intro h
    exact (both X).2.seq x.toPoint.probe (h.seq x.toPoint.probe (both Y).1)

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool

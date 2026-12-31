module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Hit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.Change.SeatChange
public import OAI.NumberTheory.Langlands.FundamentalCurve.Surface
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Link.FilmLink
import OAI.NumberTheory.Langlands.FundamentalCurve.LayerSwap

/-!
# Sample link across a seat change
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Seat.Change

open ArithmeticIntersections Arith _root_.MeasureTheory Filter TimeGroup
open scoped Ac

open Cohom

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas} [A.Valid]
    {R : Arith} {F : TFun B.R.N R.B}
    {S : Arith} {G : TFun B.R.N S.B}
    {s : Seat F} {t : Seat G} {m : BasedTMap F G} (g : Change s t m)
    (k : Film s.i (A.chTape s)) (l : Film t.i (A.chTape t))
    {X : B.R.N}

def link : k.Link l where
  F := g.f
  h := g.scales
  G := m.cT
  exact := m.exactC
  e := g.over
  τ hw := g.iso.app (A.wire hw.le)
  comm p _ _ hu hv _ := g.iso.natural (A.rad p hu.le hv.le)

theorem link_base (V : Sb (F.bundle X).obj) :
    (t.i.map (g.iso.app X).hom).push ((g.link k l).base ((s.ciso X).inv.push V)) =
      (t.ciso X).inv.push (m.sub V) := by
  apply (t.ciso X).hom_monic.push_injective
  change Mor.push _ (Mor.push _ ((g.over.app _).hom.push (m.c.sub _))) = _
  rw [← Mor.seq_push, ← Mor.seq_push, g.comm, Mor.seq_push, ← m.exactC.sub_push]
  rw [← Mor.seq_push, IsoA.inv_hom, Mor.aid_push]
  rw [← Mor.seq_push, IsoA.inv_hom, Mor.aid_push]
  rfl

theorem link_transform {w} (hw : 0 < w) (V : Sb (s.wire (A.wire hw.le ⊗ₒ X))) :
    (t.wire (A.wire hw.le) ◁ₐ (g.iso.app X).hom).push
      ((g.link k l).transform hw ((s.wire.mul _ _).inv.push V)) =
    (t.wire.mul _ _).inv.push (g.send V) :=
  LayerSwap.split g.iso g.scales.exact V

theorem paired [S.Coherent] (V : Sb (F.bundle X).obj)
    (a : ∀ w : Wide, Sb (s.wire (A.wire w.2.le ⊗ₒ X)))
    (h : k.Hit ((s.ciso X).inv.push V) (fun w => (s.wire.mul _ _).inv.push (a w)))
    (h' : l.Hit ((t.ciso X).inv.push (m.sub V))
      (fun w => (t.wire.mul _ _).inv.push (g.send (a w)))) :
    (g.link k l).Paired ((s.ciso X).inv.push V) := by
  refine ⟨_, h, ?_⟩
  rw [← g.link_base k l] at h'
  have hp := h'.pull (g.iso.app X).hom
  have hm : (t.i.map (g.iso.app X).hom).Monic := (t.i.iso _).hom_monic
  erw [hm.pull_push] at hp
  refine Eq.mp (congrArg (l.Hit _) (funext fun w => ?_)) hp
  rw [← g.link_transform k l]
  exact ((tLeft _).iso (g.iso.app X)).hom_monic.pull_push _

end OAI.NumberTheory.Langlands.FundamentalCurve.Seat.Change

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Vista
public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Value
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Price
import OAI.NumberTheory.Langlands.LatticeModifications.Test.Rich.Zero
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.Price.IsIntegral.IntegralHeart
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Eulerian views -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open _root_.CategoryTheory DG Supply PIT Emission
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {U : UFrame I} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m}


namespace Focus


lemma see [CastLaw] [CanvasLaw] {d} (b : O.fol.bill.Production O.L d)
    {g : Focus O} (h : g.Sharp) :
    g.Vista d := by
  have a := b.valid
  have y := g.ready.tails
  have valued := a.valued (y.toGood.withView h.scale) O.c
  have val (p : O.Token) (X) :
      O.credit p X = g.gauge.Y.metal.price.Z ((g.gauge.atEye p).obj X) :=
    (valued.packet X p).symm
  refine ⟨valued,g.finite,fun p X => (val p X).trans (charge_picture g p X),?_,?_⟩
  · intro x p hp
    let W := g.gauge.view (O.fol.studio.roll.obj x p)
    have e : g.gauge.Y.metal.price.Z (g.gauge.Y.lift W).1 = (len _ W : ℂ) := by
      rw [y.metal.integral.Z_iHeart, y.mass, one_mul]
    rw [val]
    exact (g.gauge.Y.metal.price.Z_iso (g.ready.step x p hp)).trans (e.trans
      (congrArg _ ((len _).iso (g.ready.snap x p hp)).symm))
  · intro r
    obtain ⟨p,w,l⟩ := a.rich.labelled r
    exact ⟨p,l,w⟩

end Focus
end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

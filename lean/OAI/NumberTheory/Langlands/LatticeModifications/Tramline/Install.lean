module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tramline.Ticket
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.RF
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast

import OAI.NumberTheory.Langlands.LatticeModifications.Bask
import OAI.NumberTheory.Langlands.LatticeModifications.FeedLamp
import OAI.NumberTheory.Langlands.LatticeModifications.Certify
import OAI.NumberTheory.Langlands.Price.Compare

/-!
# Bearing Era price instruments
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tramline

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

open DG Emission Supply Lab Pair Pair.Illum Probe

variable [CanvasLaw] [Test.RFLaw]

variable {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I}
variable {F : Face} {m : f.records I} {O : Objective (f.years I) U F m}

lemma install {g : Focus O} {d : ℕ} (v : O.fol.studio.Valid O.L d)
    (persp : Perspective g) (routes : Routes O d) :
    Window g d := by
  refine ⟨persp, v.bench O.c, routes, ?_⟩
  intro _ k t z p u hy r
  have y : g.gauge.ink.Good 1 := g.ready.tails.toGood.withView persp.sharp.scale
  exact ((v.softly O.c y t.pencil).display (v.bench O.c) r (fun _ => u) hy y.metal).of_iso
    (g.gauge.look.hComp _)


theorem install_bare [CastLaw] [DayLaw] [CoreLaw]
    {p s d} (age : (f.years I).Age U p s d F m) (inert : f.W.Inert)
    {c : Seal.Mode} (b : StarFinder f U F m c) :
    Window b.focus (F.light s) :=
  let x := CoreLaw.day inert age c
  install age.prod.valid (x.movie b).toPerspective x.routes

end OAI.NumberTheory.Langlands.LatticeModifications.Tramline

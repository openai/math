module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production

/-! # Projector service -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m}



/-- Annual link hypotheses. -/
structure Cabin (O : Objective (f.years I) U F m) (d) : Prop where
  ci : U.CI
  scenic : (f.years I).scenery.Valid U
  prod : O.fol.bill.Production O.L d

structure Projector (O : Objective (f.years I) U F m) (d) : Prop where
  spool : Nonempty (Spool f U)
  start (l : O.fol.Liner (f.setting U)) :
    l.Tracks → Nonempty (coinEye O l).Ready
  shoot (g : Focus O) :
    f.W.Inert → Routes O d → g.Sharp → g.Films → Nonempty (Lens g) → Cinematic g

class ProjectorLaw : Prop where
  run {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight}
    {U : UFrame I} {F m} {O : Objective (f.years I) U F m} {d} :
    Cabin O d → Projector O d

omit [Db.Law] in
lemma Cabin.open {d} (w : Cabin O d) : O.fol.Open :=
  ⟨rfl,w.scenic.regionSeed⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

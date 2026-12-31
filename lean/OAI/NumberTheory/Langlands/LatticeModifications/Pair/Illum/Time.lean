module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Future
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Loop.LoopTrack
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare

/-! # Illumination acceleration -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open DG

/-- The acceleration of a ringing loop. -/
abbrev Starlight.accel {I : Type} [Serre.Available.{0}]
    (f : Starlight) (c : Seal.Mode) {U : UFrame I}
    (A : f.S.Request) (F G : Face) (i : (f.S.theme I).Pad U) :
    (f.bare U F i.data c).Acc :=
  (bareDepot f.K c).accel f.y A F G i

class TimeLaw : Prop where
  accelerates {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight}
    {U : UFrame I} {A : f.S.Request} {p s F G} {i : (f.S.theme I).Pad U}
    {c : Seal.Mode} :
    f.Bright →
    Loop.Ringing U f.y p s A F G →
    Loop.Fits A F G i →
    ∀ b : StarFinder f U F i.data c, Tomorrow b.focus (f.accel c A F G i)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

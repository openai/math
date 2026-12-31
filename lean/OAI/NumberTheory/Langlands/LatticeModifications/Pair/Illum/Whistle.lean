module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Bell
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Camera
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Threads

/-! # Scripts on bare seeds -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open Pocket

namespace Starlight
variable (f : Starlight)

abbrev Note := Mor (unit f.W.stored f.regionSeed) (unit f.W.stored f.regionSeed)
abbrev Song (I : Type) := I → f.Note

/-- Annual tuning arrow on a passive wire. -/
abbrev tune (s : f.Note) (X : f.B.N) : f.B.Arr X X :=
  ringBell s (f.t.contract X)

lemma tuned (s : f.Note) (X : f.B.N) :
    f.B.s.Supports (f.regionSeed) (f.tune s X) :=
  (f.W.supports_pull_transport f.t.contract _ _).mpr (supportBell s _)

end Starlight

open DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {f : Starlight} {F : Face} {m : f.records I}


namespace Objective
variable (O : Objective (f.years I) U F m)

def note (s : f.Song I) : O.fol.seeds.edge O.root O.root :=
  Hedge.Open.static _ (H := O.fol.hedge) rfl
    _ _ rfl (fun i => f.tune (s i) _) (.of_forall fun i => f.tuned (s i) _) _

/-- Annual scalar played at the empty seed. -/
abbrev song (s : f.Song I) : Mor O.seed O.seed :=
  O.gen.map (O.note s)

end Objective

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

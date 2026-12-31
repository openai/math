module
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.EavesBase
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age

/-! # Eaves at Years -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Emission PIT Supply
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

namespace Emission.Years

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}

/-- Eaves: the mini tester at a bare station. -/
abbrev eaves (x : Years K T) (m : T.Records) (U : UFrame I) (F : Face) :=
  (x.edict m U F).mini (bareOffice F (x.viewer m))

end Emission.Years

end OAI.NumberTheory.Langlands.LatticeModifications

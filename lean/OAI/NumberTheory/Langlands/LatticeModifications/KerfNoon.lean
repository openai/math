module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloudYears
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Layout
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show

/-!
# Noon: erase the width

Performance trick. If a static-width object (a stationary
seed, the clearance of a satellite, a fee batch...)
is defined using `Years` even when definitionally
width-independent, the kernel can struggle comparing
objects down divergent definitional spines. Prefer defining
it at noon (before choosing a width, with no syntactic lamp).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands


namespace LatticeModifications

open PIT Supply ArithmeticShtukas.Galley

namespace Emission.CloudYears

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
  {A : I → Cloud} [∀ i, QLinear (A i).C] [Wires.ExtensionKit.{0,0}]
  (x : CloudYears K S A)

abbrev noonAt (r : ∀ i, Layout (A i).bench.S) : S.Scenery := fun i => {
  bench := (A i).bench
  gear := x.gear i
  rolesSeed := (r i).rolesSeed
  rolesTest := (r i).rolesTest
  regionSeed := (r i).regionSeed
  regionTest := (r i).regionTest
  stampAux := x.stampAux i
}

abbrev noon : S.Scenery :=
  x.noonAt (fun i => ⟨x.rolesSeed i,x.rolesTest i,x.regionSeed i,x.regionTest i⟩)

end Emission.CloudYears

namespace Theme.Scenery

variable {I : Type} {S : Theme I}
    (c : S.Scenery) (m : S.Records) (U : UFrame I) (F : Face)

abbrev noonHedge : Hedge (c.machine m) where
  st := m.station U F
  roles := c.rolesSeed
  region := c.regionSeed

abbrev noonSeeds :=
  (c.noonHedge m U F).grove.seeds F.plainHead.eff

end Theme.Scenery
end LatticeModifications
end OAI.NumberTheory.Langlands

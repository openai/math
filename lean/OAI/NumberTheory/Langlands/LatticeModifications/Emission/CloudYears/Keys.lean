module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloudYears
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Stage

/-!
# Spelling the seeds once for all widths

Use `(i : (x.keys U F m).Obj)` in comparisons across widths and years,
to avoid expensive definal comparisons between differently parameterized
seed graphs in argument types.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloudYears

open Supply PIT

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {A : I → Cloud} [∀ i, QLinear (A i).C] [Wires.ExtensionKit.{0,0}]

abbrev engine (x : CloudYears K S A) (m : S.Records) : Machine I where
  bench i := (A i).bench
  R i := x.gear i (m i)

abbrev bush (x : CloudYears K S A) (U : UFrame I) (F : Face) (m : S.Records) :
    Hedge (x.engine m) :=
  ⟨m.station U F, x.rolesSeed, x.regionSeed, .any _⟩

abbrev keys (x : CloudYears K S A) (U : UFrame I) (F : Face) (m : S.Records) :=
  (x.bush U F m).grove.seeds F.plainHead.eff

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloudYears

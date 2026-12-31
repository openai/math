module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.WidenBare

/-!
# Integral loop pairs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears

open PIT Supply Filter _root_.CategoryTheory DG
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I : Type} {U : UFrame I} {S : Theme I}
    [Serre.Available.{0}]

/-- Loops cut out by a fitting period pair on each auxiliary. No width or support
conditions beyond legality of the chosen arrows. -/
def WireFits (P : PairYears K S) (U : UFrame I) (F : Face) (m : S.Records)
    (s : P.Slides) {x : ((P.yr.stage U).bill F m).seeds.Obj}
    (p d : ((P.yr.stage U).bill F m).seeds.edge x x) : Prop :=
  let B := (P.yr.stage U).bill F m
  let a := B.grove.grain x.1
  ∀ᶠ i in U.f, ∃ f g : (P.yr i).bench.Arr (a.aux i) (a.aux i),
    (B.grove.shoot _ p).val i = Ent.ofEq _ _ rfl f ∧
    (B.grove.shoot _ d).val i = Ent.ofEq _ _ rfl g ∧ (s i).Fits f g

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears

module

public import OAI.NumberTheory.Langlands.CocycleBasic
public import OAI.NumberTheory.Langlands.CompactBasic

/-! Cocycles with compact target. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WireSys

open MeasureTheory.Langlands
open scoped Ac

variable {C : Ac} [Tensor C] (S : WireSys C)

/-- Splitting property for cocycles (testing compact Lie targets). -/
def AllSplit : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G] (X) (p : S.Label (X ⊗ₒ X) G),
    S.IsCocycle X p → S.CanSplit X p

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

/-- A balanced label cocycle: edges have Haar law. -/
structure Balanced (X) (p : S.Label (X ⊗ₒ X) G) : Prop extends S.IsCocycle X p where
  law : p.law = haarProb G

end OAI.NumberTheory.Langlands.WireSys

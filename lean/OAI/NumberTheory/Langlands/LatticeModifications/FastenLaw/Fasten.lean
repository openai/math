module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DepotKeys
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fixture

/-! # Fixture schedule on bare stations -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications
open Cache Emission Supply Filter

class FastenLaw : Prop where
  core [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K]
    {T : Theme I} {U : UFrame I} {x : Years K T} {p s F m}
    (a : x.Grown U p s F m)
    (w : ∀ᶠ i in U.f, (x i).Wide) (c) :
    Fixture (x.lot U F m).grove (((x.screen U F m).gen c).row 0)
      (x.lot U F m).includeGraph
  overlay [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K]
    {T : Theme I} {U : UFrame I} {x : Years K T} {p s d e F m n}
    (a : x.Age U p s d F m) (b : x.Age U p s e F n)
    (j : d ⊆ e) (cf : ∃ t ∈ d, ∀ u ∈ e, u.tempo ≤ t.tempo)
    (k : (x.stage U).Includes F m F n) (c) :
    Fixture (x.lot U F n).grove (((x.screen U F n).gen c).row 0)
      k.graph

end OAI.NumberTheory.Langlands.LatticeModifications

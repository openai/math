module

public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular
public import OAI.NumberTheory.Transcendence.Geo.SA.Topology
import OAI.NumberTheory.Transcendence.Geo.SA.Scheme

/-! # Betti regularity via semialgebraic topology -/

public section

namespace OAI.NumberTheory.Transcendence.Betti

open Geo

theorem AnRegular.assemblyStep [SATopology] : AnRegular where
  regular X s := SASpace.bettiRegular Set.univ (X.pt s)
  finite X s := SASpace.mvFinite Set.univ (X.pt s)

end OAI.NumberTheory.Transcendence.Betti

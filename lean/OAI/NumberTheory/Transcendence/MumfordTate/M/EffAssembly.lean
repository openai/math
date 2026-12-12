module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.EffPaths
public import OAI.NumberTheory.Transcendence.MumfordTate.M.EffPrimitive
public import OAI.NumberTheory.Transcendence.MumfordTate.M.EffTheorem
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactModelResults
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactDataTheorem
public import OAI.NumberTheory.Transcendence.MumfordTate.A.ModelKit
public import OAI.NumberTheory.Transcendence.MumfordTate.A.AlgorithmA

/-!
# Assembly
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Algorithm

open Effective Deep Measurement Trellis

open Curves Curves.Kernel

lemma kit [ComparingModels] [AlgorithmA] (pp : PP) [pp.Model] : SysKit pp where
  alg := AlgorithmA.geometricAlgorithm pp
  generic h := by
    have := ComparingModels.comparing pp
    exact h.comparison.generic
  tate := by
    have := ComparingModels.geo pp
    exact pp.realGeo.tate

theorem EffectiveTheorem.assemblyStep
    [AbsoluteComparison] [ComparingModels] [AlgorithmA]
    [SchAPI] [SubAPI] [FullMapAPI] [GeomAPI] [AffineAPI]
    [AnSA] [BettiCompute] [CellAPI]
    [LineAPI] [StageEff] [CarrierClaim]
    [WeakEnum] [Betti.StiffGeometry]
    [GeoSpaceTools]
    [ModelResults] (data : DataTheorem) : EffectiveTheorem := by
  obtain ⟨h, hc⟩ := data
  have := kit comparisonPP
  have br := ModelResults.boundedResult comparisonPP
  exact ⟨h, {
    mixed := mixed_search _ (access hc) br
    pure_case := pure_search _ (access hc) (primitiveSearch _) br
    restrict := restriction hc
    loops := loops
    paths := paths comparisonPP
  }⟩

end OAI.NumberTheory.Transcendence.MumfordTate.M.Algorithm

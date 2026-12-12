module

public import OAI.NumberTheory.Transcendence.MixedTate.Twists.ECTraceBridge
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Comparison
public import OAI.NumberTheory.Transcendence.Deep.Frob.Assembly
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ModelTheorem
import OAI.NumberTheory.Transcendence.Modularity.EC.Infinitesimal

/-! # ECTrace assembly step -/

public section

namespace OAI.NumberTheory.Transcendence.MixedTate.Twists

open Deep Weil Crys MumfordTate Geo

theorem ECTrace.assemblyStep
    [AdicSpec] [LogFam.EvalFacts] [DRComparison] [CTraceCurve] [ArtinKit]
    [AbsoluteComparison] (ma : PP.ModelAbsolute) [G.ModelTheorem] :
    ECTrace where
  trace pp E _ _ _ r ℓ := by
    obtain ⟨o, ho, m⟩ := ma comparisonPP inferInstance
    exact trace_rho E r ho m
      ((G.ModelTheorem.final comparisonPP).traceAgreement _
        ((sysRule comparisonPP ⊥).geometric_rat r))
      (fun _ M => ⟨inferInstance, M.rdim⟩) pp ℓ

end OAI.NumberTheory.Transcendence.MixedTate.Twists

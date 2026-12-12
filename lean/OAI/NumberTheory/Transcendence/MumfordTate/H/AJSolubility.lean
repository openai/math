module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.InputDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.H.SystemsCalc
public import OAI.NumberTheory.Transcendence.MumfordTate.F.GoodEtale
public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJSolverDefs

/-! # Solubility in systems: interface for P1 §H-AJ -/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.MumfordTate.H.AJ

def Solubility : Prop :=
  ∀ geo t φ, G.Inputs geo t φ → ComparisonAll geo → E.EtOrbit geo →
    AllSys geo (fun _ _ _ _ _ X => X.GoodEtale) →
    SolubleAll geo

end OAI.NumberTheory.Transcendence.MumfordTate.H.AJ

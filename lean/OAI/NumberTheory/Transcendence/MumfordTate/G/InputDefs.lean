module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.CoreDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.G.CrDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.D.Kernel

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate

/-- Trace agreement everywhere in a geometric class. -/
def TraceAgreementAll (geo : GeoPred) (φ : Phi) : Prop :=
  AllSys geo (fun _ _ _ _ _ X => X.TraceAgreement φ)

namespace G

/-- Additional geometric input: eigenvalues on Tate, purity and bounded degree. -/
structure Numerical (geo : GeoPred) (t : Sys ⊥ Unit) (φ : Phi) : Prop
    extends Basic geo t where
  etTate : t.EtTate
  crTate : t.CrTate φ
  crPure : AllRat geo (fun _ _ _ X => ∀ w : ℤ, X.PureWeight RI.hod w → X.CrPure φ w)
  crBoundedDeg : AllRat geo (fun _ _ _ X => X.CrBoundedDeg φ)

/-- Geometric inputs. -/
structure Geometry (geo : GeoPred) (t : Sys ⊥ Unit) (φ : Phi) : Prop
    extends Numerical geo t φ where
  valid : φ.Valid
  crFixed : AllSys geo (fun _ _ _ _ _ X => X.CrFixed φ)
  crIntegral : AllRat geo (fun _ _ _ X => X.CrIntegral φ)
  filtration : AllRat geo (fun _ _ _ X => X.FiltrationLemma)
  character : AllRat geo (fun _ _ _ X => X.CharacterLemma t)

/-- Setup for G. -/
structure Inputs (geo : GeoPred) (t : Sys ⊥ Unit) (φ : Phi) : Prop
    extends Geometry geo t φ where
  commonEt : CommonEtAll geo
  kernel : D.AllKernel geo
  fixedVector : FixedVectorAll geo
  traceAgreement : TraceAgreementAll geo φ

/-- Main step of G: assembly node. -/
def CoreTheorem : Prop :=
  ∀ geo t φ, Inputs geo t φ → ComparisonAll geo

end G
end OAI.NumberTheory.Transcendence.MumfordTate

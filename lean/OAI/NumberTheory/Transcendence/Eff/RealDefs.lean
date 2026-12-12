module

public import OAI.NumberTheory.Transcendence.Eff.ExternalDefs
public import OAI.NumberTheory.Transcendence.Eff.AlgDefs
public import OAI.NumberTheory.Transcendence.Eff.MoreData

/-! # Exact and approximate real tasks -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

/-- Give as a real algebraic number. -/
def exactR (x : ℝ) : ETask :=
  FIND z : AlgCode, (decodeAlg z : ℝ) = x

/-- Give as a complex algebraic number. -/
def exactC (x : ℂ) : ETask :=
  FIND z : ComplexCode, (decodeComplex z : ℂ) = x

/-- Approximate to arbitrary absolute precision. -/
def approxR (x : ℝ) : ETask :=
  INPUT n : ℕ, FIND q : ℚ, |x - (q : ℝ)| < (2 ^ n)⁻¹

def approxC (x : ℂ) : ETask :=
  approxR x.re ∧ₑ approxR x.im

/-! Exact representation for subfields (transcendental elements, if any,
will have no names). In particular for qbar. -/

instance repRealAlg (K : IntermediateField ℚ ℝ) : ERep K := ⟨fun x => exactR x⟩

instance repComplexAlg (K : IntermediateField ℚ ℂ) : ERep K := ⟨fun x => exactC x⟩

example : ERep qbar := inferInstance

end OAI.NumberTheory.Transcendence.Effective

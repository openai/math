module

public import OAI.NumberTheory.Langlands.HarmonicCoeff
public import OAI.NumberTheory.Langlands.HilbRep.FlowLaw
public import OAI.NumberTheory.Langlands.HilbRep.Representation
public import OAI.NumberTheory.Langlands.FRep.Defs

/-!
# Flow exponents as multiplicity spaces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands


open TimeGroup

namespace HilbRep

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Underlying finite-dimensional representation. -/
abbrev flowRep (V : HilbRep G) [FiniteDimensional ℂ V] : FRep ℂ G := .of V.rep

end HilbRep

namespace Harmonic

variable {K : Type*} [Group K] [TopologicalSpace K] (H : Harmonic K)

/-- The multiplicity space. At `d=1` this is P3 §2. We put the time twist
on the target, so an element intertwines X times `exp(-itx)` with the base. -/
abbrev M (d : Fin 3) (B : OpenSubgroup K) (X : FRep ℂ (TimeGroup B)) (t : ℝ) :=
  X.ρ.IntertwiningMap
    ((((H.base d).timeTwist (Complex.I * t)).resTime B).rep)

end Harmonic

end OAI.NumberTheory.Langlands

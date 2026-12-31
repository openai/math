module

public import OAI.NumberTheory.Langlands.Param.FixedDefs
public import OAI.NumberTheory.Langlands.Param.SpDefs
public import OAI.NumberTheory.Langlands.FiniteTime
public import OAI.NumberTheory.Langlands.ParamTwist

/-!
# Local parameters at finite places

The associated Weil–Deligne pair is described here by its Weil part and kernel part
(ker N). In particular this interpretation of Euler roots does not require the Weil
group to be totally disconnected, or inertia action to be finite.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

open WeilDegree

variable {W : Type*} [Group W] [TopologicalSpace W] [WeilDegree W]
  (P : Param (W × SU2))

/-- The Weil part (all weights, with twists). -/
def weilPart : Param W :=
  (P.spFactors.map fun b =>
    ∑ i ∈ Finset.range (b.2 + 1), b.1.twist (-(b.2 : ℂ)/2 + i)).sum

/-- The kernel part (highest weight, twist by half that weight). -/
def kerPart : Param W :=
  (P.spFactors.map fun b => b.1.twist ((b.2 : ℂ)/2)).sum

/-- Inertia fixed part of ker N. -/
def eulerPart : Param W := P.kerPart.fixed (inertia W)

/-- Local Euler roots (reciprocal zeros of the Euler polynomial), geometric convention. -/
def eulerRoots : Multiset ℂ := P.eulerPart.roots (frob W)⁻¹

/-- Euler polynomial (reciprocal of L as a function of the variable q^(-s)). -/
def euler : Polynomial ℂ := P.eulerPart.rep.euler (frob W)⁻¹

/-- Unramified parameter (inertia and SU(2) both act trivially). -/
def Unramified : Prop := P.TrivialOn ((inertia W).prod ⊤)

end OAI.NumberTheory.Langlands.Param

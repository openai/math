module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Product.Solo.ProductActs

/-! The connecting product on the quotient. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Product.Solo

open Analysis.Langlands
open scoped CompactlySupported
attribute [local instance low] InnerProductSpace.complexToReal
open CategoryTheory Sites Forms HeckeLFunctions HeckeLFunctions.Lift

variable {k : Type} [Field k] [Points k]
  {G : Ground} [ContinuousConstSMul G.Z G.Pt]
  {D : Display k} {S : Deck D G.Z}
  {U : Setup D (Div G)} {H : Harmonic G.K}
  {l : U.Leaf H} {deg : Div G →ₗ[ℝ] ℝ}
  (s : Solo G S l deg)
variable [HaveOmega k] [IsSite D]
include s

variable (J : Subgroup G.Z)

/-- Twist and restrict the action. -/
def twist : U.ext.seq.Action (S.pre J.subtype) :=
  (s.equivariance.twist (weight G)).via J.subtype

lemma twisted_pull (z x) : (s.twist J).b.pull z (s.includeB x) =
    s.includeB (normalized G H z.val x) := by
  rw [normalized_eq, map_smul, ← s.equivariant]
  exact s.equivariance.b.twist_pull (weight G) z.val _

/-- Descend the invariant pairs. -/
def descend : invariants G H J →ₗ[ℝ] Γₘ (s.twist J).b.pre :=
  (s.twist J).b.invariants.symm.toLinearMap.comp (s.includeB.restrict (fun x hx z =>
    (s.twisted_pull J z x).trans (congrArg s.includeB (hx z))))

/-- Real cohomology in degree one. Coefficients: A ⟨−1⟩. -/
def target := H1 (S.pre J.subtype).quot.J (s.twist J).a.pre
deriving AddCommGroup, Module ℝ

/-- Descend and connect. -/
def product : invariants G H J →ₗ[ℝ] s.target J :=
  (s.twist J).seq.boundary.comp (s.descend J)

/-- Restriction to the display. -/
def restrict : s.target J →ₗ[ℝ] H1 D.J U.ext.A :=
  (s.twist J).a.restrict

theorem restrict_product (x) : s.restrict J (s.product J x) = s.delta x.val :=
  (s.twist J).restrict_boundary (s.descend J x)

lemma lift_fixed (x : invariants G H J) (h : x.val ∈ plane G H deg) :
    s.planeLift ⟨x, h⟩ ∈ Deck.fixed (s.twist J).c.pull := by
  intro z
  rw [show (s.twist J).c.pull z = (s.equivariance.c.twist (weight G)).pull z.val from rfl,
    Deck.Down.twist_pull, s.lift_equivariant, ← map_smul]
  exact congrArg _ (Subtype.ext ((normalized_eq G H _ _).symm.trans (x.property z)))

theorem kernel (x) :
    s.product J x = 0 ↔ PSquare.trace x.val.1 = deg x.val.2 := by
  constructor
  · rw [← s.delta_zero_iff, ← s.restrict_product]
    exact fun h => by rw [h, map_zero]
  intro h
  exact (s.twist J).boundary_zero (s.descend J x)
    ⟨_,s.lift_fixed J x ((plane_iff _ _ _).mpr h)⟩ rfl

variable {J} {I : Subgroup G.Z}

/-- Restriction to a subgroup. -/
def via (h : I ≤ J) : s.target J →ₗ[ℝ] s.target I :=
  (s.equivariance.a.twist (weight G)).viaH J.subtype (Subgroup.inclusion h) rfl

theorem via_product (h : I ≤ J) (x) :
    s.via h (s.product J x) =
      s.product I ⟨x, fun z => x.property (Subgroup.inclusion h z)⟩ :=
  (s.equivariance.twist (weight G)).via_boundary J.subtype (v := I.subtype)
    (Subgroup.inclusion h) rfl (s.descend J x)
    (s.descend I ⟨x, fun z => x.property (Subgroup.inclusion h z)⟩) rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Product.Solo

module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Product.Solo.ProductImage
public import OAI.NumberTheory.Langlands.FundamentalCurve.Product.ProductCoeff
public import OAI.Analysis.Langlands.PSquare.ContractTrace

/-! Coefficient contraction and the connecting product. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Product

open Analysis.Langlands
open scoped CompactlySupported
attribute [local instance low] InnerProductSpace.complexToReal
open CategoryTheory Sites Forms HeckeLFunctions HeckeLFunctions.Lift

variable {k : Type} [Field k] [Points k]
  {G : Ground} [ContinuousConstSMul G.Z G.Pt]
  {D : Display k} {S : Deck D G.Z}
  {U : Setup D (Div G)} {H : Harmonic G.K}
  {l : U.Leaf H} {deg : Div G →ₗ[ℝ] ℝ}
variable {J : Subgroup G.Z} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ρ : J →* Module.End ℝ V} (orth : ∀ z v w, inner ℝ (ρ z v) (ρ z w) = inner ℝ v w)

/-- Contract the coefficients, use the product on forms. -/
def multiply (orth : ∀ z v w, inner ℝ (ρ z v) (ρ z w) = inner ℝ v w)
    (x y : coeff G H ρ) : invariants G H J :=
  ⟨(PSquare.contract x.val y.val, 0), fun z =>
    Prod.ext ((PSquare.map_contract (unitPull G H z.val) (ρ z⁻¹) (orth _) x.val y.val).trans
      (congrArg₂ (fun a b => PSquare.contract a b) (x.property z) (y.property z)))
      (map_zero (translate G z.val))⟩

namespace Solo
variable (s : Solo G S l deg)
  [HaveOmega k] [IsSite D]

theorem product_inner (x y : coeff G H ρ) :
    s.product J (multiply orth x y) = inner ℝ x.val y.val • s.starClass J := by
  rw [(s.image_line J).2]
  change (PSquare.trace (PSquare.contract x.val y.val) - deg 0) • _ = _
  rw [map_zero, sub_zero, PSquare.trace_contract]

/-- Multiplying in the invariant description indeed yields the testwise
product of sections with coefficients. -/
theorem multiply_app [FiniteDimensional ℝ V] (x y : coeff G H ρ) (X) :
    let Y := (S.pre J.subtype).incl.obj X
    ((s.descend J (multiply orth x y)).app Y).val =
      ((U.dec X).tsq (fun _ => Square.contract ((s.sections ρ x).app Y)
        ((s.sections ρ y).app Y)), 0) := by
  dsimp only
  rw [sections_app, sections_app]
  refine Prod.ext ?_ rfl
  change ((l.tensor (PSquare.contract x.val y.val)).app X) = _
  rw [PSquare.contract_eq]
  exact (s.ready.choose_spec.patterns.algebraic _ X).trans (congrArg
    (fun b => (U.dec X).tsq (fun _ => b))
    (Square.map_contract_id (l.formsAt X) x.val y.val))

end Solo
end OAI.NumberTheory.Langlands.FundamentalCurve.Product

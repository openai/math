module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Product.ProductSolo
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Family.Descends.DecDown
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.Down.DownVia
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf.LeafUse
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Continuous

/-! Equivariant harmonic sections. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Product.Solo
open scoped CompactlySupported
attribute [local instance low] InnerProductSpace.complexToReal
open CategoryTheory Sites Forms HeckeLFunctions HeckeLFunctions.Lift

variable {k : Type} [Field k] [Points k]
  {G : Ground} [ContinuousConstSMul G.Z G.Pt]
  {D : Display k} {S : Deck D G.Z}
  {U : Setup D (Div G)} {H : Harmonic G.K}
  {l : U.Leaf H} {deg : Div G →ₗ[ℝ] ℝ}
  (s : Solo G S l deg)

include s

/-- Deck descent data on the harmonic sheaf. -/
def formsAction : S.Down U.family.O :=
  (show U.family.Descends S from fun z => (s.compare z).mapping).down (Ω k)

theorem forms_isSheaf [HaveOmega k] [IsSite D] :
    Presheaf.IsSheaf D.J U.family.O :=
  have := s.good
  U.family.displayMap.isSheaf (isSheaf_omega k)

/-- Section identification. -/
def forms : H ≃ₗ[ℂ] Γₘ U.family.O :=
  LinearEquiv.ofBijective l.forms s.unary.bijective

open Filter Topology in
theorem converges (x y) :
    U.family.Converges (fun i => s.forms (x i)) (s.forms y) ↔ Tendsto x atTop (𝓝 y) :=
  s.unary.converges x y

theorem pull_forms (z v) :
    s.formsAction.pull z (s.forms v) = s.forms (H.pull z v) := by
  refine Eq.trans ?_ ((s.moves z).forms v)
  ext X
  erw [Deck.Down.pull_app, formsAction, Deco.Family.Descends.move]
  rfl

/-- Twist by ⟨−1/2⟩ and descend. -/
def formDeck (J : Subgroup G.Z) : (S.pre J.subtype).Down U.family.O :=
  (s.formsAction.twist ((algebraMap ℝ ℂ).toMonoidHom.comp (half G))).via J.subtype

theorem formDeck_pull (J z v) :
    (s.formDeck J).pull z (s.forms v) = s.forms (unitPull G H z.val v) := by
  rw [formDeck, Deck.Down.via_pull, Deck.Down.twist_pull, pull_forms, ← map_smul]
  exact congrArg _ ((algebraMap_smul ℂ _ _).trans (half_pull ..))

end OAI.NumberTheory.Langlands.FundamentalCurve.Product.Solo

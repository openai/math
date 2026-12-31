module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Product.Solo.ProductForms
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.Down.DownRep
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.DownReal

/-! Harmonic sections on the quotient, with real and complex coefficients. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Product
open scoped CompactlySupported
attribute [local instance low] InnerProductSpace.complexToReal
open CategoryTheory Sites Forms HeckeLFunctions HeckeLFunctions.Lift

variable {k : Type} [Field k] [Points k]
  {G : Ground} [ContinuousConstSMul G.Z G.Pt]
  {D : Display k} {S : Deck D G.Z}
  {U : Setup D (Div G)} {H : Harmonic G.K}
  {l : U.Leaf H} {deg : Div G →ₗ[ℝ] ℝ}

section
variable (G H) {J : Subgroup G.Z} {V : Type} [AddCommGroup V]
open scoped TensorProduct

/-- Invariant tensors with real coefficients. Left representations; the diagonal
right action uses the inverse on coefficients. -/
def coeff [Module ℝ V] (ρ : J →* Module.End ℝ V) : Submodule ℝ (H ⊗[ℝ] V) :=
  Deck.fixed fun z : J => TensorProduct.map (unitPull G H z.val).toLinearMap (ρ z⁻¹)

/-- Invariant tensors with complex coefficients. -/
def coeffC [Module ℂ V] (ρ : J →* Module.End ℂ V) : Submodule ℂ (H ⊗[ℂ] V) :=
  Deck.fixed fun z : J => TensorProduct.map (H.ρ z.val⁻¹).toLinearMap (ρ z⁻¹)

end

namespace Solo
variable (s : Solo G S l deg)
  {J : Subgroup G.Z} {V : Type} [AddCommGroup V]

section
variable [Module ℝ V] (ρ : J →* Module.End ℝ V)

/-- The sheaf with coefficients. -/
abbrev sheaf := (S.pre J.subtype).withRep ρ (s.formDeck J).underReal.pre

variable [FiniteDimensional ℝ V]

theorem isSheaf [HaveOmega k] [IsSite D] :
    Presheaf.IsSheaf (S.pre J.subtype).quot.J (s.sheaf ρ) :=
  (s.formDeck J).underReal.rep_isSheaf ρ (underReal_isSheaf _ s.forms_isSheaf)

/-- Section formula. -/
def sections : coeff G H ρ ≃ₗ[ℝ] Γₘ (s.sheaf ρ) :=
  (s.formDeck J).underReal.repDown ρ (s.forms.restrictScalars ℝ)
    (fun z => (unitPull G H z.val).toLinearMap) (s.formDeck_pull J)

theorem sections_app (x X) :
    (s.sections ρ x).app ((S.pre J.subtype).incl.obj X) =
      TensorProduct.map (l.formsAt X) LinearMap.id x.val :=
  (s.formDeck J).underReal.repDown_app ρ (s.forms.restrictScalars ℝ)
    (fun z => (unitPull G H z.val).toLinearMap) (s.formDeck_pull J) x _

end

section
variable [Module ℂ V] (ρ : J →* Module.End ℂ V)

/-- The sheaf with complex coefficients. -/
abbrev sheafC := (S.pre J.subtype).withRep ρ (s.formDeck J).pre

variable [FiniteDimensional ℂ V]

theorem isSheafC [HaveOmega k] [IsSite D] :
    Presheaf.IsSheaf (S.pre J.subtype).quot.J (s.sheafC ρ) :=
  (s.formDeck J).rep_isSheaf ρ s.forms_isSheaf

/-- Section formula. -/
def sectionsC : coeffC G H ρ ≃ₗ[ℂ] Γₘ (s.sheafC ρ) :=
  (s.formDeck J).repDown ρ s.forms _ (s.formDeck_pull J)

theorem sectionsC_app (x X) :
    (s.sectionsC ρ x).app ((S.pre J.subtype).incl.obj X) =
      TensorProduct.map (Γₘ.eval X ∘ₗ l.forms) LinearMap.id x.val :=
  (s.formDeck J).repDown_app ρ s.forms _ (s.formDeck_pull J) x _

end
end Solo
end OAI.NumberTheory.Langlands.FundamentalCurve.Product

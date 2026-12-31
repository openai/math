module

public import OAI.NumberTheory.Langlands.PeriodConstants
public import OAI.NumberTheory.Langlands.DSt
public import OAI.NumberTheory.Langlands.PeriodMatrix
public import OAI.NumberTheory.Langlands.PeriodFiber
public import OAI.NumberTheory.Langlands.PeriodDual

/-!
# Crystalline columns: definitions

Part "Local flags and Witt vectors".
See Statement in this directory for the claims on actual period rings.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Columns

open ArithmeticGeometry.Langlands

open Module
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {G E : Type} [Group G] [Field E] [Algebra ℚ_[p] E]

variable (i : G →* Gp p) (Y : FRep E G) [PeriodRings] [PeriodRingFacts]

/-- Embeddings of the maximal unramified part into the coefficient field. -/
abbrev Emb (i : G →* Gp p) (E : Type) [Field E] [Algebra ℚ_[p] E] :=
  fixedUnram i →ₐ[ℚ_[p]] E

variable (σ : Emb i E)

/-- The chosen fiber of the dual crystalline periods. -/
def D : Submodule E (Y.dual.DCris i) :=
  (PT.fiber ℚ_[p] E Y.dual (BCris.base i) σ).comap (Y.dual.DCris i).subtype

/-- Chosen fiber of semistable periods. -/
def fiber : Submodule E (Y.DSt i) :=
  (PT.fiber ℚ_[p] E Y (BSt.base i) σ).comap (Y.DSt i).subtype

/-- Frobenius on dual crystalline periods. -/
def F : Y.dual.DCris i ≃ₗ[E] Y.dual.DCris i :=
  LinearEquiv.ofBijective _ (Y.dual.DCrisPhi_bijective i)

variable (n : Emb i E → ℤ)

/-- The split-column property will hold for *any* powers satisfying
this (so in particular we needn't restrict here to n σ = 0). -/
def Suitable : Prop :=
  ∀ τ, ∀ x ∈ D i Y σ, (F i Y ^ n τ) x ∈ D i Y τ

/-- Existence with extra properties; last clause for clarity records
even the match of embeddings on the base field. -/
def CanChoose : Prop :=
  ∃ m : Emb i E → ℕ, m σ = 0 ∧
    (∀ τ x, x ∈ D i Y σ ↔ (F i Y ^ (m τ : ℤ)) x ∈ D i Y τ) ∧
    ∀ τ a, ∃ b, (BCris.phi p ^ m τ) (BCris.base i a) = BCris.base i b ∧ σ a = τ b

/-- Lift from selected fiber to all fibers. Embedding index type
is finite in our results. -/
def tilde : D i Y σ →ₗ[E] Y.dual.DCris i :=
  ∑ᶠ τ, (F i Y ^ n τ).toLinearMap ∘ₗ (D i Y σ).subtype

/-- Coordinates in project BCris, before passing to the classical ring. -/
def coords {r : ℕ} (b : Basis (Fin r) E Y.dual) :
    Y.dual.DCris i →ₗ[E] Fin r → E ⊗[ℚ_[p]] BCris p :=
  ((PT.coords b).toLinearMap.restrictScalars E).comp (Y.dual.DCris i).subtype

/-- Cokernel bridge. The dual of coker N is written ker(N.dualMap).
The last condition specifies the isomorphism by pairing periods
after inclusion into semistable periods. -/
def Bridge : Prop :=
  ∃ N : End E (fiber i Y σ),
    (∀ y, (N y).val = Y.DStN i y.val) ∧
    ∃ f : (D i Y σ) ≃ₗ[E] LinearMap.ker N.dualMap, ∀ x y, ∃ z,
      Algebra.TensorProduct.map (AlgHom.id E E) (BSt.base i) z =
        PT.dual (Y.dual.DCrisToSt i x.val).val y.val.val ∧
      TensorBase.evalAlg σ z = (f x).val y

/-- Tate twist of the original (non-dual) representation. -/
abbrev twist (m : ℕ) : FRep E G :=
  Y.twist ((algebraMap ℚ_[p] E).toMonoidHom.comp
    (((cycloQ ℚ_[p] p).toMonoidHom.comp i) ^ m))

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Columns

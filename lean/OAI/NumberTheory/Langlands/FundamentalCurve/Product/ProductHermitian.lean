module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Product.ProductInner
public import OAI.NumberTheory.Langlands.FundamentalCurve.Product.Uncomplex

/-! Complex coefficient corollary. -/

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

variable {J : Subgroup G.Z} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Underlying real representation. -/
def realRep (ρ : J →* Module.End ℂ V) : J →* Module.End ℝ V where
  toFun z := (ρ z).restrictScalars ℝ
  map_one' := by rw [map_one]; rfl
  map_mul' _ _ := by rw [map_mul]; rfl

variable {ρ : J →* Module.End ℂ V}

/-- Complex coefficient embedding into the real tensor, without normalization. -/
def realize (x : coeffC G H ρ) : coeff G H (realRep ρ) :=
  ⟨uncomplex x.val, fun z =>
    (map_uncomplex (H.ρ z.val⁻¹).toLinearMap (ρ z⁻¹) x.val).trans
      (congrArg uncomplex (x.property z))⟩

namespace Solo
variable (s : Solo G S l deg)

local instance [FiniteDimensional ℂ V] : FiniteDimensional ℝ V :=
  FiniteDimensional.trans ℝ ℂ V

theorem realize_app [FiniteDimensional ℂ V] (x : coeffC G H ρ) (X : D.Test) :
    let Y := (S.pre J.subtype).incl.obj X
    (s.sections (realRep ρ) (realize x)).app Y = uncomplex ((s.sectionsC ρ x).app Y) := by
  dsimp only
  rw [sections_app, sectionsC_app]
  exact map_uncomplex (Γₘ.eval X ∘ₗ l.forms) LinearMap.id x.val

end Solo

variable (unitary : ∀ z v w, inner ℂ (ρ z v) (ρ z w) = inner ℂ v w)

omit [ContinuousConstSMul G.Z G.Pt] in
include unitary in
lemma realRep_orth (z v w) :
    inner ℝ (realRep ρ z v) (realRep ρ z w) = inner ℝ v w :=
  congrArg Complex.re (unitary z v w)

/-- Real coefficient contraction on the realizations with a factor 1/2 for the
unnormalized embedding. -/
def multiplyC (unitary : ∀ z v w, inner ℂ (ρ z v) (ρ z w) = inner ℂ v w)
    (x y : coeffC G H ρ) : invariants G H J :=
  (2:ℝ)⁻¹ • multiply (realRep_orth unitary) (realize x) (realize y)

namespace Solo
variable (s : Solo G S l deg) [HaveOmega k] [IsSite D]

theorem product_inner_re (x y : coeffC G H ρ) :
    s.product J (multiplyC unitary x y) = (inner ℂ x.val y.val).re • s.starClass J := by
  rw [multiplyC, map_smul, s.product_inner, smul_smul]
  change ((2:ℝ)⁻¹ * inner ℝ (uncomplex x.val) (uncomplex y.val)) • _ = _
  rw [inner_uncomplex, inv_mul_cancel_left₀ two_ne_zero]

private theorem inner_i {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] (x y : X) :
    (inner ℂ (Complex.I • x) y).re = (inner ℂ x y).im := by simp [inner_smul_left]

theorem product_inner_im (x y : coeffC G H ρ) :
    s.product J (multiplyC unitary (Complex.I • x) y) =
      (inner ℂ x.val y.val).im • s.starClass J := by
  rw [s.product_inner_re]
  exact congrArg (· • s.starClass J) (inner_i x.val y.val)

end Solo
end OAI.NumberTheory.Langlands.FundamentalCurve.Product

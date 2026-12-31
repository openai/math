module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.DeckSections
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.PiChart
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Twist module coefficients by finite-dimensional representations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}

namespace Deck

universe u
variable {R : Type} [CommRing R] {G : Type} [Group G] (S : Deck D G)
variable {P Q : S.quot.Testᵒᵖ ⥤ ModuleCat.{u} R}

open scoped TensorProduct
variable {V : Type} [AddCommGroup V] [Module R V] (ρ : G →* Module.End R V)

/-- Coefficient twist by a representation. -/
def withRep (P : S.quot.Testᵒᵖ ⥤ ModuleCat.{u} R) :
    S.quot.Testᵒᵖ ⥤ ModuleCat.{u} R where
  obj X := ModuleCat.of R ((P.obj X) ⊗[R] V)
  map f := ModuleCat.ofHom <|
    TensorProduct.map (P.map f).hom (ρ (S.tag f.unop)⁻¹)
  map_id X := by
    rw [P.map_id, unop_id, tag_id, inv_one, map_one]
    exact ModuleCat.hom_ext (TensorProduct.map_id ..)
  map_comp f g := by
    rw [P.map_comp, unop_comp, tag_comp, mul_inv_rev, map_mul]
    exact ModuleCat.hom_ext (TensorProduct.map_comp ..)

theorem withRep_map {X Y : S.quot.Test} (f : X ⟶ Y) (x) :
    (S.withRep ρ P).map f.op x =
      TensorProduct.map (P.map f.op).hom (ρ (S.tag f)⁻¹) x := rfl

section
open scoped Classical
variable {ι : Type*} [Fintype ι]


/-- Read M ⊗ V in coordinates of V. -/
def coords (b : V ≃ₗ[R] (ι → R)) (M : Type*) [AddCommGroup M] [Module R M] :
    (M ⊗[R] V) ≃ₗ[R] (ι → M) :=
  (TensorProduct.congr (.refl R M) b).trans (TensorProduct.piScalarRight R R M ι)

theorem coords_tmul (b : V ≃ₗ[R] (ι → R)) {M : Type*} [AddCommGroup M] [Module R M]
    (m : M) (v : V) (i) :
    coords b M (m ⊗ₜ v) i = b v i • m := by simp [coords]

theorem coords_map (b : V ≃ₗ[R] (ι → R)) {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (x) (i) :
    coords b N (TensorProduct.map f LinearMap.id x) i = f (coords b M x i) := by
  induction x with
  | tmul _ _ => simp [coords_tmul]
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Upstairs coordinates. -/
def withRepChart (P : S.quot.Testᵒᵖ ⥤ ModuleCat.{u} R) (b : V ≃ₗ[R] (ι → R)) :
    PiChart (S.upstairs (S.withRep ρ P)) (S.upstairs P) ι where
  e X := coords b (P.obj (op (S.incl.obj X)))

  natural f x i := by
    change coords b _ (TensorProduct.map (P.map (S.incl.map f).op).hom
      (ρ (S.tag (S.incl.map f))⁻¹) x) i = _
    rw [tag_incl, inv_one, map_one]
    exact coords_map ..

/-- Upstairs section tensor isomorphism. It is characterized by the evaluation formula
below, independent of the basis. -/
def upstairsRep (P : S.quot.Testᵒᵖ ⥤ ModuleCat.{u} R) (b : V ≃ₗ[R] (ι → R)) :
    (Γₘ (S.upstairs P) ⊗[R] V) ≃ₗ[R] Γₘ (S.upstairs (S.withRep ρ P)) :=
  (coords b _).trans (S.withRepChart ρ P b).secEquiv.symm

theorem upstairsRep_app (b : V ≃ₗ[R] (ι → R)) (x) (X) :
    (S.upstairsRep ρ P b x).app X =
      TensorProduct.map (Γₘ.eval (F := S.upstairs P) X) LinearMap.id x := by
  symm
  change _ = (coords b ((S.upstairs P).obj (op X))).symm (fun i => (coords b _ x i).app X)
  apply (coords b ((S.upstairs P).obj (op X))).injective
  rw [LinearEquiv.apply_symm_apply]
  exact funext fun i => coords_map b (Γₘ.eval X) x i

set_option backward.isDefEq.respectTransparency.types false in
/-- Descent formula with coefficients. -/
def withRepInvariants (P : S.quot.Testᵒᵖ ⥤ ModuleCat.{u} R) (b : V ≃ₗ[R] (ι → R)) :
    Γₘ (S.withRep ρ P) ≃ₗ[R] fixed
      (fun g => TensorProduct.map (S.pull (P := P) g) (ρ g⁻¹)) :=
  S.invariantsEquiv _ (S.upstairsRep ρ P b) (by

    intro g x
    ext X
    rw [upstairsRep_app, pull_app, upstairsRep_app, withRep_map, tag_shift]
    erw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
    symm
    erw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
    rfl)

end

end Deck

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites

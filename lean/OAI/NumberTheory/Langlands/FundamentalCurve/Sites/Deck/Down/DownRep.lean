module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.DeckSheaf
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.Down
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! Sections with coefficients, given a model of global sections. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.Down
open CategoryTheory
open scoped TensorProduct

universe u
variable {k : Type} [CommRing k] {D : Display k} {G : Type} [Group G]
  {S : Deck D G} {R : Type} [Field R]
  {P : D.Testᵒᵖ ⥤ ModuleCat.{u} R} (A : S.Down P)
  {V : Type} [AddCommGroup V] [Module R V] [FiniteDimensional R V]
  (ρ : G →* Module.End R V)

theorem isSheaf [IsSite D] (h : Presheaf.IsSheaf D.J P) :
    Presheaf.IsSheaf S.quot.J A.pre :=
  (S.isSheaf_iff _).mpr ((Presheaf.isSheaf_of_iso_iff A.iso).mp h)

theorem rep_isSheaf [IsSite D] (h : Presheaf.IsSheaf D.J P) :
    Presheaf.IsSheaf S.quot.J (S.withRep ρ A.pre) :=
  S.isSheaf_withRep ρ (Module.finBasis R V).equivFun (A.isSheaf h)

variable {W : Type*} [AddCommGroup W] [Module R W] (e : W ≃ₗ[R] Γₘ P)

/-- Coefficient isomorphism upstairs. -/
def repUp : W ⊗[R] V ≃ₗ[R] Γₘ (S.upstairs (S.withRep ρ A.pre)) :=
  (TensorProduct.congr (e.trans (Γₘ.mapIso A.iso)) (.refl R V)).trans
    (S.upstairsRep ρ A.pre (Module.finBasis R V).equivFun)

lemma repUp_app (x X) : (A.repUp ρ e x).app X =
    TensorProduct.map (Γₘ.eval X ∘ₗ e.toLinearMap) LinearMap.id x := by
  rw [repUp, LinearEquiv.trans_apply, upstairsRep_app]
  change TensorProduct.map (Γₘ.eval X) LinearMap.id
    (TensorProduct.map (e.trans (Γₘ.mapIso A.iso)).toLinearMap LinearMap.id x) = _
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
  rfl

variable (a : G → W →ₗ[R] W)

/-- Coefficient isomorphism downstairs. -/
def repDown (h : ∀ g w, A.pull g (e w) = e (a g w)) :
    fixed (fun g => TensorProduct.map (a g) (ρ g⁻¹)) ≃ₗ[R] Γₘ (S.withRep ρ A.pre) :=
  (S.invariantsEquiv _ (A.repUp ρ e) (by
    intro g x
    ext X
    erw [S.pull_app, withRep_map, tag_shift, repUp_app, repUp_app]
    erw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
    symm
    erw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
    exact congrArg (fun f => TensorProduct.map f (ρ g⁻¹) x)
      (LinearMap.ext (fun w => congrArg (Γₘ.eval X) (h g w))))).symm

lemma repDown_app (h : ∀ g w, A.pull g (e w) = e (a g w)) (x X) : (A.repDown ρ e a h x).app X =
    TensorProduct.map (Γₘ.eval (S.up X) ∘ₗ e.toLinearMap) LinearMap.id x.val :=
  A.repUp_app ρ e x.val (S.up X)

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.Down

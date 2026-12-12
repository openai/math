module

public import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Universal property of affine opens

`IsAffineOpen.exists_appLE`, `IsAffineOpen.appLE_hom_ext`: if `U` is an
affine open of `Y`, a morphism `f : X ⟶ Y` landing in `U` is equivalent
to a morphism `Γ(Y, U) ⟶ Γ(X, ⊤)`, by `f.appLE`.
-/

public section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u

variable {X Y Z : Scheme.{u}}

namespace Scheme.Hom

lemma appLE_top (f : X ⟶ Y) : f.appLE ⊤ ⊤ le_rfl = f.appTop :=
  f.appLE_eq_app

@[reassoc]
lemma appLE_appTop (f : X ⟶ Y) (g : Y ⟶ Z) (U : Z.Opens) (h : ⊤ ≤ g ⁻¹ᵁ U) :
    g.appLE U ⊤ h ≫ f.appTop = (f ≫ g).appLE U ⊤ (fun _ _ ↦ h trivial) := by
  erw [← appLE_top, appLE_comp_appLE]

lemma appLE_appTop_apply (f : X ⟶ Y) (g : Y ⟶ Z)
    (U : Z.Opens) (h : ⊤ ≤ g ⁻¹ᵁ U) (s : Γ(Z, U)) :
    f.appTop (g.appLE U ⊤ h s) = (f ≫ g).appLE U ⊤ (fun _ _ ↦ h trivial) s :=
  ConcreteCategory.congr_hom (appLE_appTop f g U h) s

lemma appLE_congr_hom {f g : X ⟶ Y} (e : f = g) {U V} (hf : V ≤ f ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V (e ▸ hf) := by cases e; rfl

lemma appLE_congr_hom_apply {f g : X ⟶ Y} (e : f = g) {U V} (hf : V ≤ f ⁻¹ᵁ U)
    (s : Γ(Y, U)) :
    f.appLE U V hf s = g.appLE U V (e ▸ hf) s := by cases e; rfl

end Scheme.Hom

lemma Scheme.Opens.topIso_inv_eq_appLE (U : Y.Opens) :
    U.topIso.inv = U.ι.appLE U ⊤ U.ι_preimage_self.ge := by
  rw [U.ι_appLE, topIso_inv]
  rfl

namespace Scheme.Opens

/-- Lift a map landing in `U`. -/
def liftHom (U : Y.Opens) (f : X ⟶ Y) (hf : ⊤ ≤ f ⁻¹ᵁ U) : X ⟶ U :=
  IsOpenImmersion.lift U.ι f (by rw [U.range_ι]; rintro _ ⟨x, rfl⟩; exact hf trivial)

@[reassoc (attr := simp)]
lemma liftHom_ι (U : Y.Opens) (f : X ⟶ Y) (hf : ⊤ ≤ f ⁻¹ᵁ U) :
    U.liftHom f hf ≫ U.ι = f :=
  IsOpenImmersion.lift_fac ..

@[reassoc]
lemma topIso_inv_liftHom_appTop (U : Y.Opens) (f : X ⟶ Y) (hf : ⊤ ≤ f ⁻¹ᵁ U) :
    U.topIso.inv ≫ (U.liftHom f hf).appTop = f.appLE U ⊤ hf := by
  rw [topIso_inv_eq_appLE, Hom.appLE_appTop]
  exact Hom.appLE_congr_hom (U.liftHom_ι ..) _

lemma topIso_inv_liftHom_appTop_apply (U : Y.Opens) (f : X ⟶ Y)
    (hf : ⊤ ≤ f ⁻¹ᵁ U) (s : Γ(Y, U)) :
    (U.liftHom f hf).appTop (U.topIso.inv s) = f.appLE U ⊤ hf s :=
  ConcreteCategory.congr_hom (U.topIso_inv_liftHom_appTop f hf) s

end Scheme.Opens

namespace IsAffineOpen

open Scheme

variable {U : Y.Opens}

theorem appLE_hom_ext (hU : IsAffineOpen U) {f g : X ⟶ Y}
    (hf : ⊤ ≤ f ⁻¹ᵁ U) (hg : ⊤ ≤ g ⁻¹ᵁ U)
    (h : f.appLE U ⊤ hf = g.appLE U ⊤ hg) : f = g := by
  rw [← U.liftHom_ι _ hf, ← U.liftHom_ι _ hg]
  have : IsAffine U := hU
  congr 1
  apply ext_of_isAffine
  rwa [← cancel_epi U.topIso.inv, U.topIso_inv_liftHom_appTop,
    U.topIso_inv_liftHom_appTop]

theorem exists_appLE (hU : IsAffineOpen U) (φ : Γ(Y, U) ⟶ Γ(X, ⊤)) :
    ∃ f : X ⟶ Y, ∃ hf : ⊤ ≤ f ⁻¹ᵁ U, f.appLE U ⊤ hf = φ := by
  let g := X.toSpecΓ ≫ Spec.map φ ≫ hU.isoSpec.inv
  refine ⟨g ≫ U.ι, fun x _ ↦ (g x).2, ?_⟩
  rw [← Hom.appLE_appTop _ _ _ U.ι_preimage_self.ge, ← U.topIso_inv_eq_appLE]
  dsimp only [g]
  rw [Hom.comp_appTop, Hom.comp_appTop, hU.isoSpec_inv_appTop, toSpecΓ_appTop]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ΓSpecIso_naturality]

end IsAffineOpen

end AlgebraicGeometry

module

public import OAI.NumberTheory.Langlands.AG.PushMapAt
public import OAI.NumberTheory.Langlands.AG.Bund
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import OAI.NumberTheory.Langlands.AG.QC.ProjectionMap
import OAI.NumberTheory.Langlands.AG.QC.Colimits
import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf
import OAI.NumberTheory.Langlands.IsBC.CancelTensor

/-! # Affine push is exact, preserves finiteness for finite maps -/

@[expose] public section
noncomputable section

open CategoryTheory Limits
namespace OAI.NumberTheory.Langlands.AG
open Space QC

variable {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y} [HasPush f]
variable {A B : CommAlgCat.{0} k} {φ : A ⟶ B} {i : Spec B ⟶ X} {y : Y A}

def QC.pushEvMap (sq : IsPullback i (Spec.map φ) f (ofPoint y)) :
    push f ⋙ ev y ⟶ ev (i.app (𝟙 B)) ⋙ ModuleCat.restrictScalars φ.hom.toRingHom where
  app M := ConcreteCategory.ofHom {
    toFun := pushMapAt sq M
    map_add' := _root_.map_add (pushMapAt sq M)
    map_smul' := map_smulₛₗ (pushMapAt sq M)
  }
  naturality _ _ g := by ext m; exact pushMapAt_naturality sq g m

lemma QC.isIso_pushEvMap (hf : Affine f) (sq : IsPullback i (Spec.map φ) f (ofPoint y)) :
    IsIso (pushEvMap sq) := by
  have _h (M) : IsIso ((pushEvMap sq).app M) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (bijective_pushMapAt sq hf M)
  exact NatIso.isIso_of_isIso_app _


lemma Affine.preservesColimits_push (hf : Affine f) :
    PreservesColimitsOfSize.{0, 0} (push f) := by
  have h {A} (y : Y A) : PreservesColimitsOfSize.{0, 0} (push f ⋙ ev y) := by
    obtain ⟨B, φ, i, sq⟩ := hf.exists_sq (ofPoint y)
    have := isIso_pushEvMap hf sq
    exact preservesColimits_of_natIso (asIso (pushEvMap sq)).symm
  exact ⟨fun {_} _ => ⟨fun {_} => ⟨fun hc =>
    ⟨colimitOfEv fun _ y => isColimitOfPreserves (push f ⋙ ev y) hc⟩⟩⟩⟩

lemma Affine.preservesFiniteColimits_push (hf : Affine f) :
    PreservesFiniteColimits (push f) :=
  have := hf.preservesColimits_push
  ⟨fun _ _ _ => inferInstance⟩

lemma QC.IsFinite.push {M : QC X} (h : M.IsFinite) (hf : FiniteMap f) :
    ((QC.push f).obj M).IsFinite := by
  intro A y
  obtain ⟨B, φ, i, sq⟩ := hf.affine.exists_sq (ofPoint y)
  let L := M.obj (i.app (𝟙 B))
  let := φ.hom.toRingHom.toAlgebra
  let : Module A L := Module.compHom _ φ.hom.toRingHom
  have : IsScalarTower A B L := ⟨fun a b m => smul_assoc (φ a) b m⟩
  have : Module.Finite A B := hf.ring sq
  have : Module.Finite B L := h _
  have : Module.Finite A L := Module.Finite.trans B _
  let e : (((QC.push f).obj M).obj y) →ₗ[A] L :=
    { toFun := pushMapAt sq M
      map_add' := _root_.map_add (pushMapAt sq M)
      map_smul' := map_smulₛₗ (pushMapAt sq M) }
  exact Module.Finite.equiv (LinearEquiv.ofBijective e (bijective_pushMapAt sq hf.affine M)).symm

end OAI.NumberTheory.Langlands.AG

open scoped TensorProduct

lemma OAI.NumberTheory.Langlands.IsBC.cancelTensorEquiv {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}
    {M M' N N' : Type} [AddCommGroup M] [AddCommGroup M'] [AddCommGroup N] [AddCommGroup N']
    [Module R M] [Module S M'] [Module R N] [Module S N']
    {f : M →ₛₗ[σ] M'} {g : N →ₛₗ[σ] N'} (hg : IsBC g) (hf : Function.Bijective f) :
    ∃ e : M ⊗[R] N ≃+ M' ⊗[S] N', ∀ m n, e (m ⊗ₜ n) = f m ⊗ₜ g n := by
  let : Module R M' := Module.compHom _ σ
  let f' : M →ₗ[R] M' :=
    { toFun := f
      map_add' := map_add f
      map_smul' := map_smulₛₗ f }
  obtain ⟨e, he⟩ := hg.cancelTensor M' (fun _ _ => rfl)
  let d := TensorProduct.congr (LinearEquiv.ofBijective f' hf) (LinearEquiv.refl R N)
  refine ⟨d.toAddEquiv.trans e, fun m n => ?_⟩
  have hd : d (m ⊗ₜ n) = f m ⊗ₜ n := TensorProduct.congr_tmul _ _ _ _
  exact (congrArg e hd).trans (he _ _)

namespace OAI.NumberTheory.Langlands.AG

open Langlands
open Space QC

variable {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y} [HasPush f]
variable {A B : CommAlgCat.{0} k} {φ : A ⟶ B} {i : Spec B ⟶ X} {y : Y A}

lemma QC.projectionMap_at (sq : IsPullback i (Spec.map φ) f (ofPoint y))
    (M : QC X) (N : QC Y) (m) (n) :
    pushMapAt sq _ ((projectionMap f M N).app y (tmul m n)) =
    pushMapAt sq M m ⊗ₜ[B] N.map φ (sq.w_app (𝟙 B)).symm n := by
  erw [pushMapAt_apply, ← Hom.naturality, tmul_def, tensor_map_tmul]
  exact (congrArg (fun a => Hom.app a _ _) (projectionMap_counit f M N)).trans
    (tensorHom_app_tmul ..)

lemma Affine.isIso_projectionMap (hf : Affine f) (M : QC X) (N : QC Y) :
    IsIso (projectionMap f M N) := by
  refine isIso_of_app_bijective _ fun A y => ?_
  obtain ⟨B, φ, i, sq⟩ := hf.exists_sq (ofPoint y)
  obtain ⟨e, he⟩ := (N.isBC φ (sq.w_app (𝟙 B)).symm).cancelTensorEquiv (bijective_pushMapAt sq hf M)
  apply (bijective_pushMapAt sq hf _).of_comp_iff' _ |>.mp
  let e' : (((push f).obj M).tensor N).obj y ≃+
      (M.tensor ((pull f).obj N)).obj (i.app (𝟙 B)) := e
  convert e'.bijective using 1
  funext v
  induction v using tensor_induction with
  | zero => simp
  | add _ _ h h' => simpa using congrArg₂ (·+·) h h'
  | tmul m n => exact (projectionMap_at sq M N m n).trans (he _ _).symm

end OAI.NumberTheory.Langlands.AG

module

public import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
public import Mathlib.AlgebraicGeometry.AffineSpace
import OAI.NumberTheory.Transcendence.Geo.Proj.Segre

/-!
# Properties of projective and quasi-projective morphisms

Composition via Segre; finite-type morphisms of affines are quasi-projective.
-/

public section
noncomputable section

open CategoryTheory Limits

namespace CategoryTheory

variable {C : Type*} [Category* C] [HasFiniteLimits C] {X Y Z W : C}

lemma IsPullback.of_prod_snd_with_id (f : X ⟶ Y) (Z : C) :
    IsPullback prod.snd (prod.map (𝟙 Z) f) f prod.snd := by
  refine IsPullback.of_bot ?_ (prod.map_snd ..).symm (IsPullback.of_hasBinaryProduct' Z Y).flip
  rw [prod.map_fst, Category.comp_id, terminal.comp_from]
  exact (IsPullback.of_hasBinaryProduct' Z X).flip

lemma MorphismProperty.prod_map_mem (P : MorphismProperty C) [P.IsStableUnderBaseChange]
    [P.IsStableUnderComposition] {f : X ⟶ Y} {g : Z ⟶ W} (hf : P f) (hg : P g) :
    P (prod.map f g) := by
  have : prod.map f g = prod.map f (𝟙 Z) ≫ prod.map (𝟙 Y) g := by ext <;> simp
  rw [this]
  exact P.comp_mem _ _
    (of_isPullback (IsPullback.of_prod_fst_with_id f Z) hf)
    (of_isPullback (IsPullback.of_prod_snd_with_id g Y) hg)

end CategoryTheory

namespace AlgebraicGeometry

variable {X Y S : Scheme.{0}} {ι : Type} (f : X ⟶ Y) (g : Y ⟶ S)

theorem IsQuasiProjective.of_isImmersion [IsImmersion f] [QuasiCompact f] :
    IsQuasiProjective f where
  embedding := by
    obtain ⟨h, _⟩ := PSpace.exists_hom_chart (T := X) () (fun _ => 0)
    refine ⟨_, inferInstance, h, ?_⟩
    exact @IsImmersion.of_comp _ _ _ (prod.lift f h) prod.fst (by rw [prod.lift_fst]; infer_instance)
  quasiCompact := inferInstance

theorem IsProjective.of_isClosedImmersion [IsClosedImmersion f] : IsProjective f :=
  (isProjective_iff f).mpr ⟨IsQuasiProjective.of_isImmersion f, inferInstance⟩

instance : MorphismProperty.ContainsIdentities @IsQuasiProjective :=
  ⟨fun _ => .of_isImmersion _⟩

instance : MorphismProperty.ContainsIdentities @IsProjective :=
  ⟨fun _ => .of_isClosedImmersion _⟩

instance [Finite ι] : IsProjective (prod.fst : S ⨯ PSpace ι ⟶ _) :=
  ⟨ι, inferInstance, prod.snd, by
    rw [prod.lift_fst_snd]; infer_instance⟩

instance [Finite ι] : IsQuasiProjective (prod.fst : S ⨯ PSpace ι ⟶ _) :=
  IsProjective.isQuasiProjective _

set_option backward.isDefEq.respectTransparency.types false in
instance IsQuasiProjective.comp [hf : IsQuasiProjective f] [hg : IsQuasiProjective g] :
    IsQuasiProjective (f ≫ g) where
  quasiCompact :=
    have := hf.quasiCompact
    have := hg.quasiCompact
    inferInstance
  embedding := by
    obtain ⟨ι, _, a, ha⟩ := hf.embedding
    obtain ⟨κ, _, b, hb⟩ := hg.embedding
    let e := prod.lift f a ≫ prod.map (prod.lift g b) (𝟙 _) ≫
      (Limits.prod.associator S (PSpace κ) (PSpace ι)).hom ≫ prod.map (𝟙 S) (PSpace.segre κ ι)
    have : IsImmersion (prod.map (prod.lift g b) (𝟙 (PSpace ι))) :=
      MorphismProperty.prod_map_mem @IsImmersion hb inferInstance
    have : IsImmersion (prod.map (𝟙 S) (PSpace.segre κ ι)) :=
      MorphismProperty.prod_map_mem @IsImmersion inferInstance inferInstance
    have he : e ≫ prod.fst = f ≫ g := by
      unfold e
      rw [Category.assoc, Category.assoc, Category.assoc, prod.map_fst, Category.comp_id,
        Limits.prod.associator_hom, prod.lift_fst, prod.map_fst_assoc, prod.lift_fst,
        prod.lift_fst_assoc]
    refine ⟨_, inferInstance, e ≫ prod.snd, ?_⟩
    rw [← he, ← prod.comp_lift, prod.lift_fst_snd, Category.comp_id]
    unfold e
    infer_instance

instance IsProjective.comp [hf : IsProjective f] [hg : IsProjective g] :
    IsProjective (f ≫ g) := by
  obtain ⟨_, _⟩ := (isProjective_iff f).mp hf
  obtain ⟨_, _⟩ := (isProjective_iff g).mp hg
  exact (isProjective_iff _).mpr ⟨inferInstance, inferInstance⟩

instance : MorphismProperty.IsMultiplicative @IsProjective where
  comp_mem _ _ _ _ := .comp _ _

instance : MorphismProperty.IsMultiplicative @IsQuasiProjective where
  comp_mem _ _ _ _ := .comp _ _

instance (priority := low) [IsIso f] : IsProjective f := .of_isClosedImmersion f
instance (priority := low) [IsIso f] : IsQuasiProjective f := .of_isImmersion f

theorem IsQuasiProjective.comp_iff [IsQuasiProjective g] :
    IsQuasiProjective (f ≫ g) ↔ IsQuasiProjective f :=
  have := IsQuasiProjective.isSeparated g
  ⟨fun _ => .of_comp f g, fun _ => .comp f g⟩

theorem IsProjective.comp_iff [IsProjective g] :
    IsProjective (f ≫ g) ↔ IsProjective f :=
  have := IsProjective.isProper g
  ⟨fun _ => .of_comp f g, fun _ => .comp f g⟩

/-! ## Affine morphisms and affine space -/

instance [Finite ι] : IsQuasiProjective (𝔸(ι; S) ↘ S) := by
  classical
  let i : Option ι := none
  let e : { j // j ≠ i } ≃ ι :=
    (Equiv.optionSubtype i ⟨Equiv.refl _, rfl⟩).symm
  have : IsIso (AffineSpace.reindex e S) := by
    refine ⟨AffineSpace.reindex e.symm S, ?_, ?_⟩
    · have h₁ := (AffineSpace.reindex_comp (TypeCat.ofHom e.symm) (TypeCat.ofHom e) S).symm
      exact h₁.trans ((congrArg (fun f : ι → ι => AffineSpace.reindex f S)
        (funext e.apply_symm_apply)).trans (AffineSpace.reindex_id S))
    · have h₂ := (AffineSpace.reindex_comp (TypeCat.ofHom e) (TypeCat.ofHom e.symm) S).symm
      exact h₂.trans ((congrArg (fun f : {j // j ≠ i} → {j // j ≠ i} => AffineSpace.reindex f S)
        (funext e.symm_apply_apply)).trans (AffineSpace.reindex_id S))
  let h := AffineSpace.reindex e S ≫ PSpace.ofAffine S i
  have hw : h ≫ prod.fst = 𝔸(ι; S) ↘ S := by simp [h]
  have : IsOpenImmersion h := by unfold h; infer_instance
  refine ⟨⟨Option ι, inferInstance, h ≫ prod.snd, ?_⟩, inferInstance⟩
  rw [← hw, ← prod.comp_lift, prod.lift_fst_snd, Category.comp_id]
  infer_instance

theorem exists_isClosedImmersion_affineSpace [IsAffine X] [IsAffine Y]
    [LocallyOfFiniteType f] :
    ∃ (σ : Type) (_ : Finite σ) (g : X ⟶ 𝔸(σ; Y)),
      g ≫ 𝔸(σ; Y) ↘ Y = f ∧ IsClosedImmersion g := by
  let := f.appTop.hom.toAlgebra
  have : Algebra.FiniteType Γ(Y, ⊤) Γ(X, ⊤) :=
    HasRingHomProperty.appTop @LocallyOfFiniteType f inferInstance
  obtain ⟨s, hs⟩ := this.out
  let g := AffineSpace.homOfVector f (fun i : s => i.val)
  have hg : g ≫ 𝔸(↥s; Y) ↘ Y = f := AffineSpace.homOfVector_over ..
  refine ⟨s, inferInstance, g, hg, IsClosedImmersion.of_surjective_of_isAffine g ?_⟩
  let A : Subalgebra Γ(Y, ⊤) Γ(X, ⊤) :=
    { g.appTop.hom.range with
      algebraMap_mem' := fun a =>
        ⟨(𝔸(↥s; Y) ↘ Y).appTop a,
          show g.appTop _ = f.appTop a by
            rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hg]⟩ }
  have : ⊤ ≤ A := by
    rw [← hs, Algebra.adjoin_le_iff]
    exact fun a ha => ⟨AffineSpace.coord Y (⟨a, ha⟩ : s),
      AffineSpace.homOfVector_appTop_coord ..⟩
  exact fun _ => this trivial

theorem IsQuasiProjective.of_affine [IsAffine X] [IsAffine Y]
    [LocallyOfFiniteType f] : IsQuasiProjective f := by
  obtain ⟨_, _, g, hg, _⟩ := exists_isClosedImmersion_affineSpace f
  rw [← hg]
  exact .comp_isImmersion g _

theorem IsProjective.of_finite [IsAffine Y] [IsFinite f] : IsProjective f :=
  have := isAffine_of_isAffineHom f
  (isProjective_iff f).mpr ⟨.of_affine f, inferInstance⟩

end AlgebraicGeometry

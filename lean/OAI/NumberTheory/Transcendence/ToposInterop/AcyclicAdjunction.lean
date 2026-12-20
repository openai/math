module

public import OAI.NumberTheory.Transcendence.ToposInterop.Acyclic
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Recognizing derived adjunction counits

For computations it's useful to know exactly which chain map
represents the derived counit. We give a direct formulation: if
a complex computes a right derived functor, the ordinary counit
exhibits the computed answer as the right adjoint value in the
derived category.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.ToposInterop

open CategoryTheory DerivedCategory

variable {C D : Type*} [Category* C] [Category* D]

/-- The universal property of a counit at X. -/
def IsCounit (L : D ⥤ C) {M : D} {X : C} (ε : L.obj M ⟶ X) : Prop :=
  ∀ Y, Function.Bijective (fun f : Y ⟶ M => L.map f ≫ ε)

section

variable {L : D ⥤ C} {M : D} {X : C}

lemma IsCounit.of_iso {M' : D} {X' : C} {ε' : L.obj M' ⟶ X'}
    (h : IsCounit L ε')
    (ε : L.obj M ⟶ X) (i : M ⟶ M') (j : X ⟶ X') [IsIso i] [IsIso j]
    (e : ε ≫ j = L.map i ≫ ε') :
    IsCounit L ε := by
  intro Y
  apply (Function.Bijective.of_comp_iff'
    ((Iso.refl (L.obj Y)).homCongr (asIso j)).bijective _).mp
  convert (h Y).comp ((Iso.refl Y).homCongr (asIso i)).bijective using 1
  ext f
  simp [e]

lemma isCounit_of_essSurj {B : Type*} [Category* B] (T : B ⥤ D) [T.EssSurj]
    (ε : L.obj M ⟶ X)
    (h : ∀ Z, Function.Bijective (fun f : T.obj Z ⟶ M => L.map f ≫ ε)) :
    IsCounit L ε := by
  intro Y
  let Z := T.objPreimage Y
  let i : T.obj Z ≅ Y := T.objObjPreimageIso Y
  apply (Function.Bijective.of_comp_iff'
    ((L.mapIso i.symm).homCongr (Iso.refl X)).bijective _).mp
  convert (h Z).comp (i.symm.homCongr (Iso.refl M)).bijective using 1
  ext f
  simp

end

variable [Abelian C] [Abelian D]
variable {L : D ⥤ C} [L.Additive] {F : C ⥤ D} [F.Additive]
variable (adj : L ⊣ F)

def cxAdj : onCx L ⊣ onCx F where
  unit := NatTrans.mapHomologicalComplex adj.unit _
  counit := NatTrans.mapHomologicalComplex adj.counit _
  left_triangle_components _ := HomologicalComplex.hom_ext _ _ (fun _ => adj.left_triangle_components _)
  right_triangle_components _ := HomologicalComplex.hom_ext _ _ (fun _ => adj.right_triangle_components _)

open CochainComplex.IsKInjective

variable [HasDerivedCategory C] [HasDerivedCategory D]

lemma Q_surjective {X I : CochainComplex C ℤ} [I.IsKInjective]
    (g : Q.obj X ⟶ Q.obj I) :
    ∃ f : X ⟶ I, Q.map f = g := by
  obtain ⟨g',e⟩ := (Qh_map_bijective _ I).surjective
    ((quotientCompQhIso C).hom.app X ≫ g ≫ (quotientCompQhIso C).inv.app I)
  obtain ⟨f,rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g'
  refine ⟨f, (cancel_epi ((quotientCompQhIso C).hom.app X)).mp ?_⟩
  rw [← NatTrans.naturality, Functor.comp_map, e]
  simp

lemma homotopy_of_Q_eq {X I : CochainComplex C ℤ} [I.IsKInjective]
    {f g : X ⟶ I} (e : Q.map f = Q.map g) :
    Nonempty (Homotopy f g) := by
  refine ⟨HomotopyCategory.homotopyOfEq _ _ ((Qh_map_bijective _ I).injective ?_)⟩
  change (HomotopyCategory.quotient C (.up ℤ) ⋙ Qh).map f = (HomotopyCategory.quotient C (.up ℤ) ⋙ Qh).map g
  rw [← cancel_mono ((quotientCompQhIso C).hom.app I),
    NatTrans.naturality, NatTrans.naturality, e]

open Limits
variable [PreservesFiniteLimits L] [PreservesFiniteColimits L]

def qCounit (X : CochainComplex C ℤ) :
    L.mapDerivedCategory.obj (Q.obj ((onCx F).obj X)) ⟶ Q.obj X :=
  L.mapDerivedCategoryFactors.hom.app ((onCx F).obj X) ≫ Q.map ((cxAdj adj).counit.app X)

lemma qCounit_naturality {X X' : CochainComplex C ℤ} (f : X ⟶ X') :
    qCounit adj X ≫ Q.map f =
      L.mapDerivedCategory.map (Q.map ((onCx F).map f)) ≫ qCounit adj X' := by
  unfold qCounit
  rw [Category.assoc, L.mapDerivedCategoryFactors_hom_naturality_assoc,
    ← Q.map_comp, ← Q.map_comp]
  exact congrArg _ (Q.congr_map ((cxAdj adj).counit.naturality f).symm)

lemma qCounit_map {X : CochainComplex C ℤ} {Y : CochainComplex D ℤ}
    (f : Y ⟶ (onCx F).obj X) :
    L.mapDerivedCategory.map (Q.map f) ≫ qCounit adj X =
      L.mapDerivedCategoryFactors.hom.app Y ≫ Q.map (((cxAdj adj).homEquiv Y X).symm f) := by
  unfold qCounit
  rw [L.mapDerivedCategoryFactors_hom_naturality_assoc, Adjunction.homEquiv_counit, Q.map_comp]

lemma isCounit_injective (I : CochainComplex C ℤ)
    [I.IsKInjective] [CochainComplex.IsKInjective ((onCx F).obj I)] :
    IsCounit L.mapDerivedCategory (qCounit adj I) := by
  refine isCounit_of_essSurj Q _ ?_
  intro Y
  constructor
  · intro f g h
    obtain ⟨f,rfl⟩ := Q_surjective f
    obtain ⟨g,rfl⟩ := Q_surjective g
    dsimp only at h
    rw [qCounit_map, qCounit_map, cancel_epi] at h
    obtain ⟨k⟩ := homotopy_of_Q_eq h
    rw [← ((cxAdj adj).homEquiv Y I).apply_symm_apply f,
      ← ((cxAdj adj).homEquiv Y I).apply_symm_apply g]
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    exact Q_map_eq_of_homotopy _ ((F.mapHomotopy k).compLeft _)
  · intro g
    obtain ⟨f,e⟩ := Q_surjective (L.mapDerivedCategoryFactors.inv.app Y ≫ g)
    refine ⟨Q.map (((cxAdj adj).homEquiv Y I) f), ?_⟩
    dsimp only
    rw [qCounit_map, Equiv.symm_apply_apply, e, Iso.hom_inv_id_app_assoc]

/-- The ordinary counit at a complex computing the right derived functor
is also a counit in the derived category. -/
theorem Computes.isCounit {X : CochainComplex C ℤ} (h : Computes F X) :
    IsCounit L.mapDerivedCategory (qCounit adj X) := by
  obtain ⟨I,j,⟨b,_⟩,inj,q,q'⟩ := h.witness
  have : F.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj
  have : I.IsKInjective := CochainComplex.isKInjective_of_injective I b
  have (i : ℤ) : Injective (((onCx F).obj I).X i) := F.injective_obj (I.X i)
  have : CochainComplex.IsKInjective ((onCx F).obj I) :=
    CochainComplex.isKInjective_of_injective _ b
  exact (isCounit_injective adj I).of_iso _ _ _ (qCounit_naturality adj j)

end OAI.NumberTheory.Transcendence.ToposInterop

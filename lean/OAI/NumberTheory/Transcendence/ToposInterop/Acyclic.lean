module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-!
# Acyclic resolutions

Certificate for a complex to compute derived functors; link with
Mathlib's total derived functor on bounded-below complexes.

For the sheaf application, the certificate will consist of an
actual chain map to a bounded-below complex of injectives which is
still a quasi-isomorphism on applying the functor. We don't assume
that the Godement terms are injective!
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.ToposInterop

open CategoryTheory DerivedCategory

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

abbrev onCx (F : C ⥤ D) [F.Additive] := F.mapHomologicalComplex (ComplexShape.up ℤ)

structure Computes (F : C ⥤ D) [F.Additive] (X : CochainComplex C ℤ) : Prop where
  plus : CochainComplex.plus _ X
  witness : ∃ (I : CochainComplex C ℤ) (j : X ⟶ I),
    CochainComplex.plus _ I ∧ (∀ i, Injective (I.X i)) ∧
    QuasiIso j ∧ QuasiIso ((onCx F).map j)

lemma exists_injective [EnoughInjectives C]
    (X : CochainComplex C ℤ) (hX : CochainComplex.plus _ X) :
    ∃ (I : CochainComplex C ℤ) (j : X ⟶ I),
      CochainComplex.plus _ I ∧ (∀ i, Injective (I.X i)) ∧ QuasiIso j := by
  obtain ⟨b,_⟩ := hX
  obtain ⟨I,j,q,e,h⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective X b
  exact ⟨I,j,⟨b,h⟩,e,q⟩

namespace RF

variable [HasDerivedCategory C] [HasDerivedCategory D]

open CochainComplex (plus)

variable (F : C ⥤ D) [F.Additive]

def preIso :
    HomotopyCategory.Plus.quotient C ⋙ (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh) ⋙
      DerivedCategory.Plus.ι ≅
      CochainComplex.Plus.ι C ⋙ onCx F ⋙ Q :=
  Functor.isoWhiskerLeft (CochainComplex.Plus.ι C)
    (Functor.isoWhiskerRight (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)) Qh ≪≫
     (Functor.associator _ _ _) ≪≫ Functor.isoWhiskerLeft _ (quotientCompQhIso D))

def qIso :
    DerivedCategory.Plus.Q ⋙ DerivedCategory.Plus.ι ≅
      CochainComplex.Plus.ι C ⋙ Q :=
  DerivedCategory.Plus.QCompιIso C

theorem inverts {X Y : CochainComplex.Plus C} (f : X ⟶ Y) (hf : QuasiIso f.hom) :
    IsIso (DerivedCategory.Plus.Q.map f) := by
  rw [← isIso_iff_of_reflects_iso _ DerivedCategory.Plus.ι]
  exact (NatIso.isIso_map_iff qIso f).mpr (inferInstanceAs (IsIso (Q.map f.hom)))

variable [EnoughInjectives C]

abbrev functor : CochainComplex.Plus C ⥤ DerivedCategory D :=
  DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι

def postIso :
    HomotopyCategory.Plus.quotient C ⋙ (DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus) ⋙
      DerivedCategory.Plus.ι ≅ functor F :=
  Functor.isoWhiskerRight (DerivedCategory.Plus.quotientCompQhIso C)
    (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι)

def unit : CochainComplex.Plus.ι C ⋙ onCx F ⋙ Q ⟶ functor F :=
  (preIso F).inv ≫ Functor.whiskerLeft _ (Functor.whiskerRight F.rightDerivedFunctorPlusUnith _) ≫
    (postIso F).hom

lemma isIso_unit_of_injective (I : CochainComplex.Plus C)
    (e : ∀ i, Injective (I.obj.X i)) :
    IsIso ((unit F).app I) :=
  inferInstanceAs (IsIso ((preIso F).inv.app I ≫
    DerivedCategory.Plus.ι.map
      (F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.quotient C).obj I)) ≫
    (postIso F).hom.app I))

lemma isIso_map {X Y : CochainComplex.Plus C} (f : X ⟶ Y) (hf : QuasiIso f.hom) :
    IsIso ((functor F).map f) := by
  have := inverts f hf
  change IsIso (DerivedCategory.Plus.ι.map
    (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map f)))
  infer_instance

theorem isIso_unit {X : CochainComplex.Plus C} (h : Computes F X.obj) :
    IsIso ((unit F).app X) := by
  obtain ⟨I,j,hI,e,q,q'⟩ := h.witness
  let f : X ⟶ (⟨I,hI⟩ : CochainComplex.Plus C) := ObjectProperty.homMk j
  have := isIso_unit_of_injective F ⟨I,hI⟩ e
  have := isIso_map F f q
  rw [← isIso_comp_right_iff _ ((functor F).map f), ← (unit F).naturality,
    isIso_comp_right_iff]
  exact inferInstanceAs (IsIso (Q.map ((onCx F).map j)))

section

variable {X Y : CochainComplex C ℤ}

/-- Value on a bounded-below complex. -/
abbrev obj (hX : plus _ X) : DerivedCategory D :=
  (functor F).obj ⟨X,hX⟩

def map (hX : plus _ X) (hY : plus _ Y) (f : X ⟶ Y) :
    obj F hX ⟶ obj F hY :=
  (functor F).map (ObjectProperty.homMk f)

lemma map_comp {Z : CochainComplex C ℤ}
    (hX : plus _ X) (hY : plus _ Y) (hZ : plus _ Z) (f : X ⟶ Y) (g : Y ⟶ Z) :
    map F hX hZ (f ≫ g) = map F hX hY f ≫ map F hY hZ g :=
  (functor F).map_comp (ObjectProperty.homMk f : (⟨X,hX⟩ : CochainComplex.Plus C) ⟶ ⟨Y,hY⟩)
    (ObjectProperty.homMk g : (⟨Y,hY⟩ : CochainComplex.Plus C) ⟶ ⟨Z,hZ⟩)

abbrev compare (hX : plus _ X) : Q.obj ((onCx F).obj X) ⟶ obj F hX :=
  (unit F).app ⟨X,hX⟩

lemma naturality (hX : plus _ X) (hY : plus _ Y) (f : X ⟶ Y) :
    Q.map ((onCx F).map f) ≫ compare F hY = compare F hX ≫ map F hX hY f :=
  (unit F).naturality
    (ObjectProperty.homMk f : (⟨X,hX⟩ : CochainComplex.Plus C) ⟶ ⟨Y,hY⟩)

instance (hX : plus _ X) (hY : plus _ Y) (f : X ⟶ Y) [hf : QuasiIso f] :
    IsIso (map F hX hY f) :=
  isIso_map F _ hf

/-- Comparison by resolving `X` via `j : X ⟶ I`. -/
def byResolution {I : CochainComplex C ℤ}
    (hX : plus _ X) (j : X ⟶ I) (q : QuasiIso j) (h : Computes F I) :
    Q.obj ((onCx F).obj I) ≅ obj F hX :=
  have : IsIso (compare F h.plus) := isIso_unit F h
  asIso (compare F h.plus) ≪≫ (asIso (map F hX h.plus j)).symm

variable {I J : CochainComplex C ℤ}
variable (hX : plus _ X) (j : X ⟶ I) (q : QuasiIso j) (h : Computes F I)
variable (hY : plus _ Y) (k : Y ⟶ J) (q' : QuasiIso k) (h' : Computes F J)

lemma byResolution_map :
    (byResolution F hX j q h).hom ≫ map F hX h.plus j = compare F h.plus := by
  change (compare F h.plus ≫ inv (map F hX h.plus j)) ≫ _ = _
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

lemma unit_byResolution :
    Q.map ((onCx F).map j) ≫ (byResolution F hX j q h).hom = compare F hX := by
  rw [← cancel_mono (map F hX h.plus j), Category.assoc, byResolution_map,
    naturality F hX h.plus]

lemma byResolution_naturality
    (f : X ⟶ Y) (g : I ⟶ J) (e : j ≫ g = f ≫ k) :
    Q.map ((onCx F).map g) ≫ (byResolution F hY k q' h').hom =
      (byResolution F hX j q h).hom ≫ map F hX hY f := by
  rw [← cancel_mono (map F hY h'.plus k),
    Category.assoc, byResolution_map,
    naturality F h.plus h'.plus,
    Category.assoc, ← map_comp, ← e, map_comp F _ h.plus,
    ← Category.assoc, byResolution_map]

end
end RF

open Limits HomologicalComplex

lemma plus_map {X : CochainComplex C ℤ} (h : CochainComplex.plus _ X)
    (F : C ⥤ D) [F.Additive] :
    CochainComplex.plus _ ((onCx F).obj X) :=
  let ⟨b,_⟩ := h
  ⟨b,inferInstance⟩

lemma quasiIso_natIso {K : Type*} [Category* K] {F G : K ⥤ CochainComplex C ℤ}
    (e : F ≅ G) {X Y : K} (f : X ⟶ Y) :
    QuasiIso (F.map f) ↔ QuasiIso (G.map f) :=
  quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (e.app X) (e.app Y) (e.hom.naturality f).symm)

lemma Computes.transport
    {C' D' : Type*} [Category* C'] [Category* D'] [Abelian C'] [Abelian D']
    {F : C ⥤ D} [F.Additive] {X : CochainComplex C ℤ} (h : Computes F X)
    (L : C ⥤ C') [L.Additive] [L.IsEquivalence]
    (R : D ⥤ D') [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    (G : C' ⥤ D') [G.Additive] (e : F ⋙ R ≅ L ⋙ G) :
    Computes G ((onCx L).obj X) := by
  obtain ⟨I,j,hI,inj,q,q'⟩ := h.witness
  refine ⟨plus_map h.plus _, _, (onCx L).map j, plus_map hI _, fun i => L.injective_obj _, ?_, ?_⟩
  · infer_instance
  exact (quasiIso_natIso (NatIso.mapHomologicalComplex e _) j).mp
    (inferInstanceAs (QuasiIso ((onCx R).map ((onCx F).map j))))

lemma Computes.transport_left
    {C' : Type*} [Category* C'] [Abelian C']
    {F : C ⥤ D} [F.Additive] {X : CochainComplex C ℤ} (h : Computes F X)
    (L : C ⥤ C') [L.Additive] [L.IsEquivalence]
    (G : C' ⥤ D) [G.Additive] (e : F ≅ L ⋙ G) :
    Computes G ((onCx L).obj X) :=
  h.transport L (𝟭 D) G (F.rightUnitor ≪≫ e)

end OAI.NumberTheory.Transcendence.ToposInterop

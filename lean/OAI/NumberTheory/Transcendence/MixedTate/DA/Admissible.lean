module

public import Mathlib.CategoryTheory.Localization.Monoidal.Basic
public import OAI.NumberTheory.Transcendence.MixedTate.DA.Triangulated
public import OAI.NumberTheory.Transcendence.Curves.DG.Tensor
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Monoidal
import OAI.NumberTheory.Transcendence.Geo.Deligne.Excise
import OAI.NumberTheory.Transcendence.Geo.Point.ProdProperty
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Peel

/-!
# Preservation of motivic relations under geometric operations

The input up to isomorphism for base change and monoidal structure
on DAgm.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory

namespace OAI.NumberTheory.Transcendence

namespace Cell

variable {C D : Type*} [Category* C] [Category* D]

section
variable (F : C ⥤ D)

/-- Comparison for cones of pair maps. -/
def mapSquareIso {X Y U V : C}
    (a : V ⟶ U) (b : V ⟶ Y) (i : U ⟶ X) (p : Y ⟶ X) (w : a ≫ i = b ≫ p) :
    (cone (pairMap b i a p w)).map F ≅
      cone (pairMap (F.map b) (F.map i) (F.map a) (F.map p)
        (by rw [← F.map_comp, w, F.map_comp])) :=
  mapConeIso F _ ≪≫ coneIso _ _ (mapPairIso F _) (mapPairIso F _)
    (mapPairIso_naturality F b i a p w).symm

/-- Comparison for rationalization test. -/
def mapConeNsmulIso (A : Cell C) (n : ℕ) :
    (cone (n • 𝟙 A)).map F ≅ cone (n • 𝟙 (A.map F)) :=
  mapConeIso F _ ≪≫ coneIso _ _ (Iso.refl _) (Iso.refl _) (by simp)

variable {X Y : C} {I : Type*} [Fintype I] (p : Y ⟶ X) (σ : I → (Y ⟶ Y))

@[reassoc] lemma map_galDiff :
    mapMap F (galDiff σ) ≫ (mapSingleIso F Y).hom =
      (mapSingleIso F Y).hom ≫ galDiff (fun i => F.map (σ i)) := by
  simp [galDiff, mapMap_sum, Preadditive.sum_comp, Preadditive.comp_sum,
    Preadditive.sub_comp, Preadditive.comp_sub, mapSingleIso_naturality]

def mapGalSourceIso :
    (cone (galDiff σ)).map F ≅ cone (galDiff (fun i => F.map (σ i))) :=
  mapConeIso F _ ≪≫ coneIso _ _ (mapSingleIso F Y) (mapSingleIso F Y)
    (map_galDiff F σ).symm

def mapGalTargetIso (X : C) :
    (cone (0 : single X ⟶ single X)).map F ≅
      cone (0 : single (F.obj X) ⟶ single (F.obj X)) :=
  mapConeIso F _ ≪≫ coneIso _ _ (mapSingleIso F X) (mapSingleIso F X) (by simp)

@[reassoc] lemma map_galMap (h) :
    mapMap F (galMap p σ h) ≫ (mapGalTargetIso F X).hom =
      (mapGalSourceIso F σ).hom ≫
        galMap (F.map p) (fun i => F.map (σ i))
          (fun i => by rw [← F.map_comp, h]) := by
  simp only [galMap, mapGalTargetIso, mapGalSourceIso, Iso.trans_hom, coneIso_hom]
  rw [Category.assoc, mapConeIso_naturality_assoc, coneMap_comp, coneMap_comp]
  simp only [mapSingleIso_naturality]

/-- Comparison for the Galois test. -/
def mapGalIso (h) :
    (cone (galMap p σ h)).map F ≅
      cone (galMap (F.map p) (fun i => F.map (σ i)) (fun i => by rw [← F.map_comp, h])) :=
  mapConeIso F _ ≪≫ coneIso _ _ (mapGalSourceIso F σ) (mapGalTargetIso F X)
    (map_galMap F p σ h).symm

end

section

variable {X Y X' Y' : C} (f : Y ⟶ X) (f' : Y' ⟶ X') (a : Y ≅ Y') (b : X ≅ X')
  (h : a.hom ≫ f' = f ≫ b.hom)

/-- Change pair by a commuting iso. -/
def pairIso (h : a.hom ≫ f' = f ≫ b.hom) : pair f ≅ pair f' :=
  coneIso _ _ (singleIso a) (singleIso b) (by simp [← singleMap_comp, h])

@[simp] lemma pairIso_hom :
    (pairIso f f' a b h).hom = pairMap f f' a.hom b.hom h := rfl

@[simp] lemma pairIso_inv :
    (pairIso f f' a b h).inv = pairMap f' f a.inv b.inv
      (by rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, b.hom_inv_id,
            Category.comp_id]) := rfl

end

lemma thick_of_single {G : Cell C → Prop} (h : ∀ X, Thick G (single X)) (A : Cell C) :
    Thick G A := by
  induction A using coneInduction with
  | base => exact .empty
  | attach B ih X n f => exact .cone f (.shift n (h X)) ih
  | iso _ _ a ih => exact .of_iso a.symm ih

lemma DGF.thick_all {G : Cell D → Prop} (F : DGF C D)
    (h : ∀ X, Thick G (F.obj (single X))) (A : Cell C) : Thick G (F.obj A) := by
  apply F.thick (G := fun B => ∃ X, single X = B)
  · rintro _ ⟨X,rfl⟩
    exact h X
  · exact thick_of_single (fun X => .of ⟨X,rfl⟩) A

end Cell

open AlgebraicGeometry

variable {k l : Type} [Field k] [Field l]

namespace SmFT

/-- A functor compatible with base change (in the weak sense that
schematically it's cartesian), also sending affine lines to affine lines. -/
structure Geometric (F : SmFT k ⥤ SmFT l) : Prop where
  cart : ∃ ρ : ∀ X, (F.obj X).X ⟶ X.X, ∀ {X Y} (f : X ⟶ Y),
    IsPullback (ρ X) (F.map f).base.hom f.base.hom (ρ Y)
  affineLine (X : SmFT k) :
    ∃ e : F.obj (X.prod (line k)) ≅ (F.obj X).prod (line l),
      e.hom ≫ fst _ _ = F.map (fst _ _)

namespace Geometric

variable {F : SmFT k ⥤ SmFT l}

lemma empty (s : Geometric F) {X : SmFT k} (h : IsEmpty X.X) :
    IsEmpty (F.obj X).X := by
  obtain ⟨ρ,_⟩ := s.cart
  exact ⟨fun x => h.false (ρ X x)⟩

variable {X Y U V : SmFT k} {a : V ⟶ U} {b : V ⟶ Y} {i : U ⟶ X} {p : Y ⟶ X}

lemma nis (s : Geometric F) (e : IsNisExcision i.base.hom p.base.hom) :
    IsNisExcision (F.map i).base.hom (F.map p).base.hom := by
  obtain ⟨ρ,h⟩ := s.cart
  exact e.baseChange (h i) (h p)

lemma pullback (s : Geometric F)
    (sq : IsPullback a.base.hom b.base.hom i.base.hom p.base.hom) :
    IsPullback (F.map a).base.hom (F.map b).base.hom (F.map i).base.hom
      (F.map p).base.hom := by
  obtain ⟨ρ,h⟩ := s.cart
  refine .of_right ?_ ?_ (h i)
  · rw [← (h a).w, ← (h p).w]
    exact (h b).paste_horiz sq
  · simp only [← SFT.comp_hom, ← comp_base, ← F.map_comp, pb_comm sq]

lemma gal (s : Geometric F) {I : Type} {σ : I → (Y ⟶ Y)} (g : Gal p σ) :
    Gal (F.map p) (fun j => F.map (σ j)) := by
  obtain ⟨ρ,h⟩ := s.cart
  have hov (j) : F.map (σ j) ≫ F.map p = F.map p := by rw [← F.map_comp, g.over]
  refine ⟨MorphismProperty.of_isPullback (h p) g.fin,
    MorphismProperty.of_isPullback (h p) g.etale,
    MorphismProperty.of_isPullback (h p) g.surj,
    hov, ?_, ?_⟩
  · intro j
    obtain ⟨e,w⟩ := g.perm j
    exact ⟨e, fun t => by rw [← F.map_comp, w]⟩
  intro K _ x y e
  obtain ⟨j,ej,un⟩ := g.transitive ((ρ Y).pt x) ((ρ Y).pt y)
    (by rw [(h p).pt_comm, (h p).pt_comm, e])
  refine ⟨j, (h p).pt_ext ?_ ?_, fun t et => un t ?_⟩
  · rw [← (h (σ j)).pt_comm, ej]
  · rw [← Scheme.pt.pt_comp, ← SFT.comp_hom, ← comp_base, hov, e]
  · exact ((h (σ t)).pt_comm x).trans (congrArg (ρ Y).pt et)

open DAgm Cell in
lemma test (s : Geometric F) {A} (hA : Test A) :
    ∃ B, Test B ∧ Nonempty (A.map F ≅ B) := by
  cases hA with
  | rat A n hn => exact ⟨_, .rat _ n hn, ⟨mapConeNsmulIso ..⟩⟩
  | empty X h => exact ⟨_, .empty _ (s.empty h), ⟨mapSingleIso ..⟩⟩
  | nis e h => exact ⟨_, .nis (s.nis e) (s.pullback h), ⟨mapSquareIso ..⟩⟩
  | gal h => exact ⟨_, .gal (s.gal h), ⟨mapGalIso ..⟩⟩
  | line X =>
      obtain ⟨e,w⟩ := s.affineLine X
      exact ⟨_, .line (F.obj X), ⟨mapPairIso F _ ≪≫
        pairIso _ _ e (Iso.refl _) (by simpa using w)⟩⟩

lemma admissible (s : Geometric F) : DAgm.DGAdmissible (Cell.mapDG F) := by
  intro A hA
  obtain ⟨_,hB,⟨e⟩⟩ := s.test hA
  exact Cell.Thick.of_iso e (.of hB)

end Geometric

lemma geometric_baseChange (u : Sp l ⟶ Sp k) : Geometric (baseChangeFunctor u) where
  cart := ⟨fun X => (X.toSFT.cart u).hom, fun f => (SFT.comm_baseChange f.base u).pb⟩
  affineLine X := by
    refine ⟨baseChangeProdIso X _ u ≪≫ prodIso (Iso.refl _) (baseChangeLineIso u), ?_⟩
    change ((baseChangeProdIso X _ u).hom ≫ prodMap (𝟙 _) _) ≫ _ = _
    simp

lemma geometric_tensorLeft (X : SmFT k) : Geometric (tensorLeft X) where
  cart := ⟨fun Y => (snd X Y).base.hom,
    fun f => (SFT.isPullback_id_prodMap _ f.base).flip⟩
  affineLine Y := by
    refine ⟨(α_ X Y (line k)).symm, ?_⟩
    change (α_ X Y (line k)).inv ≫ fst _ _ = prodMap (𝟙 _) (fst _ _)
    apply prod_ext <;> simp [assoc_inv_prod]

end SmFT

namespace DAgm

open Cell

lemma admissible_baseChange (u : Sp l ⟶ Sp k) :
    DGAdmissible (mapDG (SmFT.baseChangeFunctor u)) :=
  (SmFT.geometric_baseChange u).admissible

lemma admissible_tensorLeft (A : Cell (SmFT k)) :
    DGAdmissible (tensorLeftDG (MonoidalCategory.tensor (SmFT k)) A) := by
  intro B hB
  refine (tensorRightDG (MonoidalCategory.tensor (SmFT k)) B).thick_all ?_ A
  intro X
  exact Thick.of_iso (tensorSingleLeft _ X B)
    ((SmFT.geometric_tensorLeft X).admissible B hB)

lemma admissible_tensorRight (B : Cell (SmFT k)) :
    DGAdmissible (tensorRightDG (MonoidalCategory.tensor (SmFT k)) B) := by
  intro A hA
  exact Thick.of_iso (β_ A B) (admissible_tensorLeft B A hA)

variable {A B : Cell (SmFT k)}

lemma null_tensor_left (h : Null A) (B : Cell (SmFT k)) : Null (A ⊗ B) :=
  dg_null _ (admissible_tensorRight B) h

lemma null_tensor_right (A : Cell (SmFT k)) (h : Null B) : Null (A ⊗ B) :=
  dg_null _ (admissible_tensorLeft A) h

lemma null_baseChange (u : Sp l ⟶ Sp k) (h : Null A) :
    Null (A.map (SmFT.baseChangeFunctor u)) :=
  dg_null _ (admissible_baseChange u) h

lemma W_baseChange (u : Sp l ⟶ Sp k) {f : A ⟶ B} (h : W k f) :
    W l (mapMap (SmFT.baseChangeFunctor u) f) :=
  dg_w _ (admissible_baseChange u) f h

instance : (W k).IsMonoidal where
  whiskerLeft A _ _ g hg := by
    have := dg_w _ (admissible_tensorLeft A) g hg
    rw [tensorLeftDG_mapHom] at this
    exact this
  whiskerRight f hf B := dg_w _ (admissible_tensorRight B) f hf

end DAgm
end OAI.NumberTheory.Transcendence


/-- For `simp only [dagm_cells]`: express DAgm objects and arrows in terms
of cells where possible. Use *only*, since some lemmas go against
regular simp (e.g. merging functor maps). -/
register_simp_attr dagm_cells

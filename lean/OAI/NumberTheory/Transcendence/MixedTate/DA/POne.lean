module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.MoreSite
public import OAI.NumberTheory.Transcendence.MixedTate.DA.Triangulated
public import OAI.NumberTheory.Transcendence.MixedTate.DA.Tate
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Line
import OAI.NumberTheory.Transcendence.Geo.Deligne.Detect

/-!
# Splitting off T from the projective line

Octahedral axiom identifies T with [A1/Gm]. Excision identifies
the latter with [P1/chart 1]. The resulting triangle splits by
A1-invariance via the point at infinity.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Pretriangulated CategoryTheory.Triangulated MonoidalCategory
open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

variable (k : Type) [Field k]

namespace SmFT
open ProjectiveLine

def lineChart (i : Fin 2) : line k ⟶ pOne k :=
  ⟨⟨ofPoly k i, ofPoly_π ..⟩⟩

lemma lineChart_hom (i : Fin 2) :
    (lineChart k i).base.hom = ofPoly k i := rfl

def pInfty : base k ⟶ pOne k :=
  linePt (0 : k) ≫ lineChart k 1

instance (i : Fin 2) : IsOpenImmersion (lineChart k i).base.hom :=
  inferInstanceAs (IsOpenImmersion (ofPoly k i))

lemma lineChart_nis :
    IsNisExcision (lineChart k 1).base.hom (lineChart k 0).base.hom := by
  apply IsOpenExcision.isNisExcision
  apply IsOpenExcision.of_or
  intro x
  apply Or.symm
  change x ∈ Set.range (ofPoly k 0) ∨ x ∈ Set.range (ofPoly k 1)
  rw [range_ofPoly, range_ofPoly]
  change x ∈ chart (Sp k) 0 ⊔ chart (Sp k) 1
  rw [chart_zero_sup_one]
  trivial

lemma lineChart_preimage :
    (lineChart k 0).base.hom ⁻¹ᵁ (lineChart k 1).base.hom.opensRange =
      (Gm.toA1 k).hom.opensRange := by
  change ofPoly k 0 ⁻¹ᵁ (ofPoly k 1).opensRange = _
  rw [opensRange_ofPoly, preimage_ofPoly _ (by decide), Gm.opensRange_toA1]
  rfl

/-- A cartesian square is determined by the opens. -/
lemma exists_pb_open {k : Type} [Field k]
    {X Y U V : SmFT k} (f : X ⟶ Y) (i : U ⟶ X) (j : V ⟶ Y)
    [IsOpenImmersion i.base.hom] [IsOpenImmersion j.base.hom]
    (h : f.base.hom ⁻¹ᵁ j.base.hom.opensRange = i.base.hom.opensRange) :
    ∃ g : U ⟶ V, IsPullback g.base.hom i.base.hom j.base.hom f.base.hom := by
  let x := i.base.hom ≫ f.base.hom
  have hr : Set.range x ⊆ Set.range j.base.hom := by
    rintro _ ⟨z, rfl⟩
    change f.base.hom (i.base.hom z) ∈ _
    change i.base.hom z ∈ f.base.hom ⁻¹ᵁ j.base.hom.opensRange
    rw [h]
    exact ⟨z, rfl⟩
  let g := IsOpenImmersion.lift _ _ hr
  have fac : g ≫ j.base.hom = i.base.hom ≫ f.base.hom := IsOpenImmersion.lift_fac ..
  have hg : g ≫ V.π = U.π := by rw [← j.base.over, ← Category.assoc, fac]; simp
  exact ⟨⟨⟨g, hg⟩⟩, IsOpenImmersion.isPullback _ _ _ _ fac.symm h⟩

end SmFT

namespace DAgm
open SmFT Cell

lemma isIso_line_toBase :
    IsIso ((Q k).map (singleMap (line k).toBase)) := by
  let f : line k ⟶ (base k).prod (line k) := (λ_ (line k)).inv
  have : IsIso f := inferInstanceAs (IsIso (λ_ (line k)).inv)
  have : IsIso (singleMap f) := inferInstanceAs (IsIso ((singleFunctor _).map f))
  rw [show (line k).toBase = f ≫ fst _ _ from Subsingleton.elim ..,
    singleMap_comp, Functor.map_comp]
  infer_instance

lemma singleMap_to_line {k : Type} [Field k] {X : SmFT k}
    (f g : X ⟶ line k) :
    (Q k).map (singleMap f) = (Q k).map (singleMap g) := by
  have := isIso_line_toBase k
  rw [← cancel_mono ((Q k).map (singleMap (line k).toBase))]
  simp only [← Functor.map_comp, ← singleMap_comp, comp_toBase]

lemma isIso_base_to_line (f : base k ⟶ line k) :
    IsIso ((Q k).map (singleMap f)) := by
  refine ⟨(Q k).map (singleMap (line k).toBase), ?_, ?_⟩
  · rw [← Functor.map_comp, ← singleMap_comp,
      Subsingleton.elim (f ≫ _) (𝟙 _), singleMap_id, (Q k).map_id]
  · rw [← Functor.map_comp, ← singleMap_comp, singleMap_to_line _ (𝟙 _),
      singleMap_id, (Q k).map_id]

lemma t_iso_pair_line :
    Nonempty ((Q k).obj (T k) ≅ (Q k).obj (Cell.pair (torusToLine k))) := by
  let f := torusPt (1 : kˣ)
  let g := torusToLine k
  have comm : (Q k).map (singleMap f) ≫ (Q k).map (singleMap g) =
      (Q k).map (singleMap (f ≫ g)) := by rw [singleMap_comp, (Q k).map_comp]
  have h := triangle_distinguished (singleMap (f ≫ g))
  let o := someOctahedron comm (triangle_distinguished _) (triangle_distinguished _) h
  have iso : IsIso o.triangle.mor₃ :=
    (Triangle.isZero₂_iff_isIso₃ _ o.mem).mp
      (Triangle.isZero₃_of_isIso₁ _ h (isIso_base_to_line k (f ≫ g)))
  exact ⟨(asIso o.triangle.mor₃).symm⟩

lemma t_iso_pair_chart :
    Nonempty ((Q k).obj (T k) ≅ (Q k).obj (Cell.pair (lineChart k 1))) := by
  have : IsOpenImmersion (torusToLine k).base.hom :=
    inferInstanceAs (IsOpenImmersion (Gm.toA1 k).hom)
  obtain ⟨g, hg⟩ := exists_pb_open (lineChart k 0) (torusToLine k)
    (lineChart k 1) (lineChart_preimage k)
  exact ⟨(t_iso_pair_line k).some ≪≫ qIso (W_nis (lineChart_nis k) hg)⟩

open Preadditive

lemma split_triangle {k : Type} [Field k] (R : Triangle (DAgm k))
    (hR : R ∈ distTriang (DAgm k)) (r : R.obj₂ ⟶ R.obj₁)
    (h : R.mor₁ ≫ r = 𝟙 _) :
    ∃ f : R.obj₃ ⟶ R.obj₂,
      f ≫ R.mor₂ = 𝟙 _ ∧ R.mor₂ ≫ f = 𝟙 _ - r ≫ R.mor₁ := by
  obtain ⟨f, hf⟩ := R.yoneda_exact₂ hR (𝟙 _ - r ≫ R.mor₁)
    (by rw [comp_sub, ← Category.assoc, h]; simp)
  refine ⟨f, ?_, hf.symm⟩
  have := R.epi₂ hR (R.mor₃_eq_zero_of_mono₁ hR (mono_of_mono_fac h))
  rw [← cancel_epi R.mor₂, ← Category.assoc, ← hf, sub_comp, Category.assoc,
    comp_distTriang_mor_zero₁₂ R hR]
  simp

/-- The projective line contains T as the complement of the constant summand. -/
theorem pOne_split :
    ∃ (f : (Q k).obj (T k) ⟶ (Q k).obj (single (pOne k)))
      (g : (Q k).obj (single (pOne k)) ⟶ (Q k).obj (T k)),
      f ≫ g = 𝟙 _ ∧
        g ≫ f = 𝟙 _ - (Q k).map (singleMap ((pOne k).toBase ≫ pInfty k)) := by
  let i := lineChart k 1
  let r := (pOne k).toBase ≫ linePt (0 : k)
  have h : (Q k).map (singleMap i) ≫ (Q k).map (singleMap r) = 𝟙 _ := by
    rw [← (Q k).map_comp, ← singleMap_comp, singleMap_to_line _ (𝟙 _),
      singleMap_id, (Q k).map_id]
  let g := (Q k).map (inCone (singleMap i))
  obtain ⟨f, hf, hg⟩ := split_triangle _ (triangle_distinguished (singleMap i)) _ h
  change (Q k).obj (cone (singleMap i)) ⟶ (Q k).obj (single (pOne k)) at f
  change f ≫ g = 𝟙 _ at hf
  let e : (Q k).obj (T k) ≅ (Q k).obj (cone (singleMap i)) := (t_iso_pair_chart k).some
  refine ⟨e.hom ≫ f, g ≫ e.inv, ?_, ?_⟩
  · rw [Category.assoc, ← Category.assoc f, hf]; simp
  · rw [Category.assoc, e.inv_hom_id_assoc, pInfty, ← Category.assoc,
      singleMap_comp, (Q k).map_comp]
    exact hg

end DAgm
end OAI.NumberTheory.Transcendence

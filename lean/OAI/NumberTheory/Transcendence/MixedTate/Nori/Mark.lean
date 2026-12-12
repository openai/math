module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

public import OAI.NumberTheory.Transcendence.MixedTate.AV.MarkCell
public import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda

/-! # Geometry of finite markings -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.SFT

universe u
variable (S : Scheme.{u}) (ι : Type u) [Finite ι]

def markIso : (∐ fun _ : ι => S) ≅ (markObj S ι).X :=
  (PreservesCoproduct.iso (forget S) (fun _ : ι => base S)).symm

variable {ι}

@[reassoc] lemma markIso_in (i : ι) :
    Sigma.ι _ i ≫ (markIso S ι).hom = (markIn S i).hom :=
  ι_comp_sigmaComparison (forget S) (fun _ : ι => base S) i

instance (i : ι) : IsOpenImmersion (markIn S i).hom := by
  rw [← markIso_in]
  change IsOpenImmersion (Sigma.ι (fun _ => S) i ≫ (markIso S ι).hom)
  have h : IsOpenImmersion (Sigma.ι (fun _ => S) i) :=
    inferInstanceAs (IsOpenImmersion (colimit.ι (Discrete.functor (fun _ : ι => S)) ⟨i⟩))
  exact IsOpenImmersion.comp _ _


variable (ι)
def markHomeo : (Σ _ : ι, S) ≃ₜ (markObj S ι).X :=
  (sigmaMk _).trans (markIso S ι).hom.homeomorph

variable {ι}
@[simp] lemma markHomeo_mk (i : ι) (x : S) :
    markHomeo S ι ⟨i,x⟩ = (markIn S i).hom x := by
  unfold markHomeo
  rw [Homeomorph.trans_apply, sigmaMk_mk, ← markIso_in]
  rfl

lemma mark_cases (x : (markObj S ι).X) : ∃ i : ι, ∃ y : S, (markIn S i).hom y = x := by
  obtain ⟨⟨i,y⟩,rfl⟩ := (markHomeo S ι).surjective x
  exact ⟨i,y,(markHomeo_mk ..).symm⟩

lemma mark_unique {i j : ι} {x y : S} (h : (markIn S i).hom x = (markIn S j).hom y) :
    i = j := by
  rw [← markHomeo_mk, ← markHomeo_mk] at h
  exact congrArg Sigma.fst ((markHomeo S ι).injective h)

variable {S} {X : SFT S}

lemma range_markMap (d : ι → (base S ⟶ X)) :
    Set.range (markMap d).hom = ⋃ i, Set.range (d i).hom := by
  simp only [← markIn_markMap d]

  apply Set.Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    obtain ⟨i,y,rfl⟩ := mark_cases S x
    exact Set.mem_iUnion.mpr ⟨i,y,rfl⟩
  · rw [Set.iUnion_subset_iff]
    rintro i _ ⟨x,rfl⟩
    exact ⟨(markIn S i).hom x,rfl⟩

lemma mark_source (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtSource P]
    {Y : Scheme.{u}} (f : (markObj S ι).X ⟶ Y)
    (h : ∀ i, P ((markIn S i).hom ≫ f)) : P f := by
  rw [← P.cancel_left_of_respectsIso (markIso S ι).hom]
  have eq : (markIso S ι).hom ≫ f = Sigma.desc (fun i => (markIn S i).hom ≫ f) := by
    apply Sigma.hom_ext
    intro i
    rw [markIso_in_assoc, Sigma.ι_comp_desc]
  rw [eq]
  exact IsZariskiLocalAtSource.sigmaDesc h

lemma closed_section (f : base S ⟶ X) : IsClosedImmersion f.hom := by
  have : IsClosedImmersion (f.hom ≫ X.π) := by rw [f.over]; change IsClosedImmersion (𝟙 S); infer_instance
  exact IsClosedImmersion.of_comp _ X.π

lemma stalks_mark (d : ι → (base S ⟶ X)) : SurjectiveOnStalks (markMap d).hom := by
  apply mark_source
  intro i
  change SurjectiveOnStalks (markIn S i ≫ markMap d).hom
  rw [markIn_markMap]
  have := closed_section (d i)
  infer_instance


lemma closedMap_mark (d : ι → (base S ⟶ X)) : IsClosedMap (markMap d).hom := by
  intro F hF
  have eq : (markMap d).hom '' F =
      ⋃ i, (d i).hom '' ((markIn S i).hom ⁻¹' F) := by
    simp only [← markIn_markMap d]
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨i,y,rfl⟩ := mark_cases S x
      exact Set.mem_iUnion.mpr ⟨i,y,hx,rfl⟩
    · rw [Set.iUnion_subset_iff]
      rintro i _ ⟨y,hy,rfl⟩
      exact ⟨(markIn S i).hom y,hy,rfl⟩
  rw [eq]
  apply isClosed_iUnion_of_finite
  intro i
  have := closed_section (d i)
  exact (d i).hom.isClosedEmbedding.isClosedMap _ (hF.preimage (markIn S i).hom.continuous)

lemma inj_mark_of_closed [Nonempty S] (d : ι → (base S ⟶ X)) (h : IsClosedImmersion (markMap d).hom) :
    Function.Injective d := by
  intro i j hij
  rw [← markIn_markMap d i, ← markIn_markMap d j] at hij
  let x : S := Classical.ofNonempty
  apply mark_unique S (x := x) (y := x)
  apply (markMap d).hom.isClosedEmbedding.injective
  exact congrArg (fun f => f.hom x) hij

variable {k : Type u} [Field k] [IsAlgClosed k]

def sectionClosed (A : SchFT k) : (base (Sp k) ⟶ A) ≃ closedPoints A.X :=
  Equiv.trans
    { toFun := fun f => ⟨f.hom, f.over⟩
      invFun := fun p => ⟨p.val, p.property⟩ }
    (pointEquivClosedPoint A.π)

variable {A : SchFT k}

lemma sectionClosed_val (f : base (Sp k) ⟶ A) :
    (sectionClosed A f).val = f.hom (IsLocalRing.closedPoint k) := rfl

set_option backward.isDefEq.respectTransparency false in
lemma section_inj (f g : base (Sp k) ⟶ A) {x y : Sp k}
    (h : f.hom x = g.hom y) : f = g :=
  (sectionClosed A).injective (Subtype.ext (by
    rw [sectionClosed_val, sectionClosed_val]
    convert h using 2 <;> exact Subsingleton.elim ..))

lemma closed_mark {d : ι → (base (Sp k) ⟶ A)} (hd : Function.Injective d) :
    IsClosedImmersion (markMap d).hom := by
  have := stalks_mark d
  constructor
  rw [Topology.IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap]
  refine ⟨(markMap d).hom.continuous, ?_, closedMap_mark d⟩
  intro x y h
  obtain ⟨i,x,rfl⟩ := mark_cases _ x
  obtain ⟨j,y,rfl⟩ := mark_cases _ y
  obtain rfl := Subsingleton.elim x y
  have he : (d i).hom x = (d j).hom x := by
    rw [← markIn_markMap d i, ← markIn_markMap d j]
    exact h
  rw [hd (section_inj _ _ he)]

variable {R : Type u} [CommRing R] [IsLocalRing R]

def markPt (s : S.pt R) (J : Type u) [Finite J] : J ≃ (markObj S J).pt s :=
  Equiv.ofBijective (fun i => (markIn S i).pt (basePt s)) (by
    constructor
    · intro i j h
      exact mark_unique S (x := s.support) (y := s.support)
        (congrArg Scheme.pt.support (congrArg Subtype.val h))
    · intro x
      obtain ⟨i,y,h⟩ := mark_cases S x.val.support
      let t := x.val.lift (markIn S i).hom ⟨y,h⟩
      have ht : (markIn S i).hom.pt t = x.val := Scheme.pt.pt_lift ..
      have e : t = s := by
        have e : ((markIn S i).hom ≫ (markObj S J).π).pt t = s := by
          rw [Scheme.pt.pt_comp, ht, x.property]
        rw [(markIn S i).over, show (base S).π = 𝟙 S from rfl, Scheme.pt.pt_id] at e
        exact e
      exact ⟨i,Subtype.ext ((congrArg _ e.symm).trans ht)⟩)

lemma markPt_apply (s : S.pt R) (i : ι) :
    markPt s ι i = (markIn S i).pt (basePt s) := rfl

@[simp] lemma markMap_pt (s : S.pt R) (d : ι → (base S ⟶ X)) (i : ι) :
    (markMap d).pt (markPt s ι i) = (d i).pt (basePt s) := by
  rw [← markIn_markMap d i]
  rfl

end AlgebraicGeometry.SFT

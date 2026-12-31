module

public import OAI.NumberTheory.Langlands.AG.Space
public import OAI.NumberTheory.Langlands.AG.OpenDefs
public import OAI.NumberTheory.Langlands.AG.AffSpace.Basic
public import Mathlib.Topology.Irreducible
import OAI.NumberTheory.Langlands.AG.PerfectionPoint
import OAI.NumberTheory.Langlands.AG.SpaceOpen
import OAI.NumberTheory.Langlands.AG.AffSpace.Affine
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
import Mathlib.RingTheory.Spectrum.Prime.Polynomial

/-!
# Breeze: open with irreducible fibers

In particular, the perfect-affine-space projection.
-/

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space

variable {k : Type} [CommRing k] {X Y Z : Space k}

public structure Breeze (f : X ⟶ Y) : Prop where
  isOpenMap : IsOpenMap (ptMap f)
  fiber (y : Y.Pt) : IsPreirreducible (ptMap f ⁻¹' {y})


namespace Breeze

open Langlands

public lemma preimage {f : X ⟶ Y} (hf : Breeze f) {s : Set Y.Pt} (hs : IsPreirreducible s) :
    IsPreirreducible (ptMap f ⁻¹' s) :=
  hs.preimage_of_isPreirreducible_fiber _ hf.isOpenMap hf.fiber

public lemma comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : Breeze f) (hg : Breeze g) :
    Breeze (f ≫ g) := by
  constructor <;> rw [show ptMap (f ≫ g) = ptMap g ∘ ptMap f from funext (ptMap_comp _ _)]
  · exact hg.isOpenMap.comp hf.isOpenMap
  · exact fun z => hf.preimage (hg.fiber z)

public lemma of_injective {f : X ⟶ Y} (ho : IsOpenMap (ptMap f)) (hi : Function.Injective (ptMap f)) :
    Breeze f :=
  ⟨ho,fun _ => ((Set.subsingleton_singleton).preimage hi).isPreirreducible⟩

public lemma of_openImm {f : X ⟶ Y} (hf : OpenImm f) : Breeze f :=
  of_injective hf.isOpenMap hf.injective

open AffSpace

lemma poly_open (A : CommAlgCat.{0} k) (ι : Type) :
    IsOpenMap (ptMap (Spec.map (polyMap A ι))) := by
  rw [show ptMap (Spec.map (polyMap A ι)) =
      (ptSpec A).symm ∘ primeMap (polyMap A ι) ∘ ptSpec (Poly A ι)
      from funext fun x => by exact (ptSpec A).injective (by simp)]
  exact (ptSpec A).symm.isOpenMap.comp
    ((show IsOpenMap (primeMap (polyMap A ι)) from MvPolynomial.isOpenMap_comap_C).comp (ptSpec _).isOpenMap)

lemma poly_pb (A : CommAlgCat.{0} k) (ι : Type) (x : X A) :
    IsPullback (ofSpec A ι ≫ AffSpace.map (ofPoint x) ι) (Spec.map (polyMap A ι))
      (π X ι) (ofPoint x) := by
  rw [← ofSpec_π]
  exact (AffSpace.isPullback (ofPoint x) ι).of_iso (asIso (ofSpec A ι)).symm
    (.refl _) (.refl _) (.refl _) (by simp) (by simp) (by simp) (by simp)

lemma aff_open (X : Space k) (ι : Type) : IsOpenMap (ptMap (π X ι)) := by
  intro U hu
  refine (pt_isOpen ..).mpr fun {A} x => ?_
  rw [show point x = ptMap (ofPoint x) ∘ (ptSpec A).symm from funext fun _ => by simp,
      Set.preimage_comp,← (poly_pb _ _ x).flip.pt_image_preimage]
  exact ((poly_open _ _) _ (hu.preimage (continuous_ptMap _))).preimage (ptSpec A).symm.continuous


public lemma affine (X : Space k) (ι : Type) : Breeze (AffSpace.π X ι) := by
  refine ⟨aff_open X ι, ?_⟩
  intro x
  induction x using Pt.inductionField with
  | point K x =>
    let A := CommAlgCat.of k K
    have e : {point x ⊥} = Set.range (ptMap (ofPoint x)) := by
      rw [range_ptMap_ofPoint]
      exact Set.range_unique.symm
    have : PreirreducibleSpace (PrimeSpectrum (Poly A ι)) :=
      inferInstanceAs (PreirreducibleSpace (PrimeSpectrum (MvPolynomial ι K)))
    rw [e, ← (poly_pb _ _ x).range_ptMap,
      ← (ptSpec _).symm.surjective.range_comp]
    rw [← Set.image_univ]
    exact PreirreducibleSpace.isPreirreducible_univ.image _
      ((continuous_ptMap _).comp (ptSpec _).symm.continuous).continuousOn

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

public lemma perfect_affine (X : Space k) (ι : Type) :
    Breeze (prod.fst : X ×ₛ (AffSpace (pt k) ι).perfection p ⟶ X) := by
  let T := AffSpace (pt k) ι
  let f : X ×ₛ T.perfection p ⟶ X ×ₛ T := prod.map (𝟙 X) (perfection.proj p T)
  let e : X ×ₛ T ≅ AffSpace X ι :=
    { hom := ⟨fun z => (z.1,z.2.2),fun _ _ => rfl⟩
      inv := ⟨fun z => (z.1,(),z.2),fun _ _ => rfl⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }
  have hf : PerfectEquiv p f :=
    fun A _ => Function.bijective_id.prodMap (PerfectEquiv.proj p T A)
  have : IsIso e.hom := ⟨e.inv,rfl,rfl⟩
  change Breeze (f ≫ e.hom ≫ π _ _)
  exact (of_injective hf.isHomeomorph.isOpenMap hf.isHomeomorph.bijective.injective).comp
    ((of_openImm (OpenImm.of_isIso _)).comp (affine X ι))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Breeze

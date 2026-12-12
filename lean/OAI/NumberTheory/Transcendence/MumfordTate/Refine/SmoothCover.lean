module

public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.RH
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.SupportLift
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Compactify
import OAI.NumberTheory.Transcendence.Geo.Deligne.Faithful
import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda

/-! # Smooth affine refinements

* `exists_smoothAffine_cover`: one smooth affine covering a given
  variety on valuation points.
* `exists_compactification_support` and `exists_compactification`:
  SNC compactification of a whole cell of smooth affines.

These situations should not be confused. In the first, the target
can be arbitrary, even nonreduced, and no compatibility with a
diagram is asserted. In the second, **all** terms are already
smooth affine, and their good compactifications are chosen compatible
with all arrows of the cell.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
namespace OAI.NumberTheory.Transcendence.Refine

variable {K : Type} [Field K]

def SmoothAffine (X : SchFT K) : Prop := Smooth X.π ∧ IsAffine X.X

lemma SmoothAffine.of_iso {X Y : SchFT K} (h : SmoothAffine Y) (e : X ≅ Y) :
    SmoothAffine X := by
  obtain ⟨hs,ha⟩ := h
  constructor
  · rw [← e.hom.over]
    infer_instance
  · exact IsAffine.of_isIso e.hom.hom

set_option backward.isDefEq.respectTransparency.types false in
private lemma combine {X : SchFT K} {ι : Type*} [Finite ι]
    {Y : ι → SchFT K} (f : ∀ i, Y i ⟶ X) (h : ∀ i, SmoothAffine (Y i)) :
    ∃ (Z : SchFT K) (g : Z ⟶ X), SmoothAffine Z ∧
      ∀ i, ∃ k : Y i ⟶ Z, k ≫ g = f i := by
  have : ∀ i, IsAffine (Y i).X := fun i ↦ (h i).2
  let q := Sigma.desc (fun i ↦ (Y i).π)
  have hs : Smooth q := IsZariskiLocalAtSource.sigmaDesc (fun i ↦ (h i).1)
  have ha : IsAffine (∐ fun i ↦ (Y i).X) := by infer_instance
  have : IsSFT q := { }
  refine ⟨⟨_, q⟩, ⟨Sigma.desc (fun i ↦ (f i).hom), ?_⟩, ⟨hs,ha⟩, ?_⟩
  · dsimp [q]
    refine Sigma.hom_ext _ _ (fun i ↦ ?_)
    rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, SFT.Hom.over]
  · intro i
    refine ⟨⟨Sigma.ι (fun i ↦ (Y i).X) i, Sigma.ι_comp_desc (fun i ↦ (Y i).π) i⟩,
      SFT.Hom.ext (Sigma.ι_comp_desc (fun i ↦ (f i).hom) i)⟩

variable [CharZero K] [Resolution] [SnPair.ProjectiveInputs]

private lemma exists_smoothAffine_lift (X : SchFT K)
    {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    {s : (Sp K).pt V} (x : X.pt s) :
    ∃ (Y : SchFT K) (f : Y ⟶ X), SmoothAffine Y ∧ x ∈ Set.range f.pt := by
  obtain ⟨W,z,g,rfl,_⟩ := Deligne.lift_dominant X x
  obtain ⟨i,y,e⟩ := Scheme.OpenCover.exists_pt W.U.X.affineCover z.val
  let p := W.U.X.affineCover.f i
  have : Smooth (p ≫ W.U.π) := by unfold p; infer_instance
  have : IsSFT (p ≫ W.U.π) := { }
  let Y : SchFT K := ⟨_,p ≫ W.U.π⟩
  let f : Y ⟶ W.U := ⟨p,rfl⟩
  have py : Y.π.pt y = s :=
    (Scheme.pt.pt_comp _ _ _).trans ((congrArg W.U.π.pt e).trans z.prop)
  have fy : f.pt (s := s) ⟨y,py⟩ = z := Subtype.ext e
  exact ⟨Y, f ≫ g, ⟨inferInstanceAs (Smooth (p ≫ W.U.π)),
      inferInstanceAs (IsAffine (W.U.X.affineCover.X i))⟩,
    ⟨⟨y,py⟩, by rw [SFT.pt_comp, fy]⟩⟩

lemma exists_smoothAffine_cover [Deligne.RatioBlowup] (X : SchFT K) :
    ∃ (Y : SchFT K) (f : Y ⟶ X), SmoothAffine Y ∧ Cube.valSurj f := by
  let I := (Y : {Y : SchFT K // SmoothAffine Y}) × (Y.val ⟶ X)
  obtain ⟨t,ht⟩ := Deligne.finite_subcover (fun i : I ↦ i.2) (by
    intro V _ _ _ s x
    obtain ⟨Y,f,hY,e⟩ := exists_smoothAffine_lift X x
    exact ⟨⟨⟨Y,hY⟩,f⟩,e⟩)
  obtain ⟨Y,f,hY,h⟩ := combine (fun i : t ↦ i.val.2) (fun i ↦ i.val.1.prop)
  refine ⟨Y,f,hY,?_⟩
  intro V _ _ _ s x
  obtain ⟨i,hi,y,hy⟩ := ht x
  obtain ⟨g,e⟩ := h ⟨i,hi⟩
  exact ⟨g.pt y, by rw [← SFT.pt_comp, e]; exact hy⟩

private lemma can_extend (X : SchFT K) (h : SmoothAffine X) :
    CanExtend (SnPair.openF _) (fun Z ↦ Z.Nice ∧ IsAffine Z.U.X) X := by
  obtain ⟨hs,ha⟩ := h
  have := SnPair.ProjectiveInputs.affine X
  intro I _ Y _ f
  obtain ⟨Z,e,hZ,hg⟩ := SnPair.compactify_maps X Y f
  exact ⟨Z,e,⟨hZ, IsAffine.of_isIso e.hom.hom⟩,hg⟩

lemma exists_compactification_support
    (X : Cell (SchFT K)) (h : ∀ i, SmoothAffine (X.X i)) :
    ∃ Y : X.Supp ⥤ SNC K, Nonempty (Y ⋙ SnPair.openF _ ≅ X.suppIncl) ∧
      ∀ i, (Y.obj i).Nice ∧ IsAffine (Y.obj i).U.X :=
  X.exists_lift_support (SnPair.openF _) (fun Z ↦ Z.Nice ∧ IsAffine Z.U.X)
    (fun i ↦ can_extend _ (h i))

lemma exists_compactification
    (X : Cell (SchFT K)) (h : ∀ i, SmoothAffine (X.X i)) :
    ∃ Y : Cell (SNC K), Nonempty (Y.map (SnPair.openF _) ≅ X) ∧
      ∀ i, (Y.X i).Nice ∧ IsAffine (Y.X i).U.X :=
  X.exists_lift (SnPair.openF _) (fun Z ↦ Z.Nice ∧ IsAffine Z.U.X)
    (fun i ↦ can_extend _ (h i))

end OAI.NumberTheory.Transcendence.Refine

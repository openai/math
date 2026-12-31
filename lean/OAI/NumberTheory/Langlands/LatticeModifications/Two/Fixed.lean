module

public import OAI.NumberTheory.Langlands.LatticeModifications.Two.Geometry
public import OAI.NumberTheory.Langlands.AG.MorphismsClosedPts

import OAI.NumberTheory.Langlands.AG.UnramDiag
import OAI.NumberTheory.Langlands.AG.QuasiCompact
import OAI.NumberTheory.Langlands.AG.Projective
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback

import OAI.NumberTheory.Langlands.AG.Spectral
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.DimensionBasic

/-!
# Fixed locus and rational pieces

Fixed Grassmannian locus is projective and étale (again using rigidity),
hence finite set of open-closed k-points.
-/

@[expose] public section
noncomputable section
open CategoryTheory Function
namespace OAI.NumberTheory.Langlands.LatticeModifications.Two
open AG Space

variable {k : Type} [Field k] {A B C : CommAlgCat.{0} k}
    {q n i j l : ℕ}
    {X Y : Space k}

namespace Fixed

open Langlands

section Plain

lemma rat_open (he : Etale (toPt X)) (x : X (baseAlg k)) :
    OpenImm (ofPoint x) := by
  have : Mono (ofPoint x ≫ toPt X) := inferInstanceAs (Mono (ptIso k).inv)
  have : Mono (ofPoint x) :=
    mono_of_mono _ (toPt X)
  exact (Locally.etale_cancel
    ((OpenImm.of_isIso (ptIso k).inv).etale) he).etale_openImm

lemma ran (x : X (baseAlg k)) :
    Set.range (ptMap (ofPoint x)) = {ratPt x} := by
  rw [range_ptMap_ofPoint]
  exact Set.range_unique

lemma singleton (he : Etale (toPt X)) (x : X (baseAlg k)) :
    IsOpen {ratPt x} :=
  ran x ▸ (rat_open he x).isOpen

lemma bij [IsAlgClosed k] (he : Etale (toPt X)) :
    Bijective (ratPt (X := X)) := by
  have ht := he.smooth.locallyFinitePresentation.locallyFiniteType
  have := ht.representable.scheme
  refine ⟨ratPt_injective X, ?_⟩
  have u : IsOpen (Set.range (ratPt (X := X))) := by
    rw [Set.range_eq_iUnion]
    exact isOpen_iUnion (singleton he)
  intro p; by_contra h
  obtain ⟨x,hx⟩ := ht.exists_ratPt u.isClosed_compl.isLocallyClosed ⟨p,h⟩
  exact hx ⟨x,rfl⟩

lemma finite [IsAlgClosed k] (he : Etale (toPt X)) (hq : QuasiCompact (toPt X)) :
    Finite (X (baseAlg k)) := by
  have : DiscreteTopology X.Pt := by
    refine discreteTopology_iff_isOpen_singleton.mpr ?_
    rintro p; obtain ⟨x,rfl⟩ := (bij he).2 p
    exact singleton he x
  have := (hq.isQuasiCompact (isQuasiCompact (pt k))).compact
  have : Finite X.Pt := finite_of_compact_of_discrete
  exact .of_injective _ (bij he).1

end Plain

variable [Power k q]

variable (k q n i) in
abbrev SetSpace := (fixed q (𝟙 (Plane k n i))).space

lemma thin : Thin (toPt (SetSpace k q n i)) := by
  intro C I h _ x _
  obtain ⟨y,hy,u⟩ := resident (q := q) h x.val
  have hy' := hy.trans x.property
  exact ⟨⟨y,u y hy'⟩, ⟨rfl,Subtype.ext hy'⟩, fun z hz =>
    Subtype.ext ((Eq.symm z.property).trans (u z.val (congrArg Subtype.val hz.2)))⟩


variable (a : X ⟶ Plane k n i) (r : Rational k q n i)

def const (r : Rational k q n i) : X ⟶ Plane k n i :=
  toPt X ≫ (ptIso k).hom ≫ ofPoint r.val

lemma fix_const (x : X A) :
    (F q).app ((const r).app x) = (const r).app x := by
  change (F q).app ((Plane ..).map _ r.val) = _
  erw [(F q).naturality,r.property]
  rfl

lemma cut : Cut a (a ≫ F q) (fixed q a).ι :=
  ⟨Space.hom_ext (fun _ x => Eq.symm x.property), (fun e => Subtype.ext e),
    fun x h => ⟨⟨x,h.symm⟩,rfl⟩⟩

lemma piece_cut : Cut a (const r) (piece a r).ι :=
  ⟨Space.hom_ext (fun _ x => x.property), (fun e => Subtype.ext e),
    fun x h => ⟨⟨x,h⟩,rfl⟩⟩

def into : (piece a r).space ⟶ (fixed q a).space :=
  (fixed q a).lift (piece a r).ι (fun x => by
    change (F q).app (a.app ((piece a r).ι.app x)) = a.app ((piece a r).ι.app x)
    rw [(piece_cut a r).eq_app x]
    exact fix_const ..)

variable (q) in
def readout : (fixed q a).space ⟶ SetSpace k q n i :=
  (fixed q (𝟙 _)).lift ((fixed q a).ι ≫ a) (fun x => x.property)

abbrev rat (r : Rational k q n i) : (SetSpace k q n i) (baseAlg k) := r


lemma iso : IsPullback
    (toPt _ ≫ (ptIso k).hom) (into a r)
    (ofPoint (rat r)) (readout q a) := by
  refine isPullback_of_app (Space.hom_ext (fun _ x =>
    Subtype.ext (Eq.symm x.property))) (fun _ _ _ _ e =>
    Subtype.ext (congrArg (fixed q a).ι.app e)) ?_
  intro A b x e
  obtain rfl : b = fromBase A := (fromBase_unique b).symm
  exact ⟨⟨x.val,congrArg Subtype.val e.symm⟩,rfl,rfl⟩

variable [AmpleAPI] [Grass.API]

lemma closed : ClosedImm (fixed q a).ι :=
  (cut a).closed (projective_plane n i).proper.separated

lemma piece_closed : ClosedImm (piece a r).ι :=
  (piece_cut a r).closed (projective_plane n i).proper.separated

lemma ft : FiniteType (toPt (SetSpace k q n i)) :=
  ((closed (𝟙 (Plane k n i))).projMap.comp (projective_plane ..)).finiteType

lemma etale : Etale (toPt (SetSpace k q n i)) :=
  have := (ft (k := k) (q := q) (n := n) (i := i)).locallyFiniteType
  have := this.representable.scheme
  thin.etale (Cut.lfp ft.locallyFiniteType)


lemma into_open : OpenImm (into a r) :=
  (rat_open etale _).base (iso a r)

variable [IsAlgClosed k]

lemma finite_rational : Finite (Rational k q n i) :=
  finite (X := SetSpace k q n i) etale ft.quasiCompact

lemma sheet (p : (fixed q a).space.Pt) :
    ∃! r : Rational k q n i, p ∈ Set.range (ptMap (into a r)) := by
  simp only [(iso a _).flip.range_ptMap, ran, Set.mem_preimage, Set.mem_singleton_iff]
  obtain ⟨x,hx⟩ := (bij etale).2 (ptMap (readout q a) p)
  exact ⟨x,hx.symm,fun y hy => (bij etale).1 (hy.symm.trans hx.symm)⟩

lemma sheet_X (p : X.Pt) (hp : p ∈ fixedPts q a) :
    ∃ r : Rational k q n i, p ∈ Set.range (ptMap (piece a r).ι) := by
  obtain ⟨p,rfl⟩ := hp
  obtain ⟨r,⟨z,rfl⟩,_⟩ := sheet a p
  exact ⟨r,z,ptMap_comp (into a r) (fixed q a).ι z⟩



lemma dense {d e : ℕ} (hd : e < d) (h : Model X d)
    (g : ∀ r : Rational k q n i, Model (piece a r).space e) :
    Dense (fixedPts q a)ᶜ := by
  intro x
  have := h.projective.finiteType.representable.scheme
  have := pt_quasiSober X
  obtain ⟨y,hy,le⟩ := pt_exists_isMin x
  refine Specializes.mem_closed le isClosed_closure (subset_closure ?_)
  intro hf
  obtain ⟨r,t,rfl⟩ := sheet_X a y hf
  have eq := (dimCl_of_closedEmbedding (piece_closed a r).pt t).symm.trans (h.pure _ hy)
  apply not_lt_of_ge (dimCl_le_dim t)
  rw [eq,(g r).dim]
  exact_mod_cast hd

end Fixed

namespace Change

lemma zero [Power k q] (b : Letter) (x : Graph k q n (i+1) A) :
    (compare b).appL x = 0 ↔ (fixed q gu).mem x := by
  change _ ↔ (F q).app (gu.app x) = gu.app x
  cases b
  · refine (Band.shift_zero (inF ((gm).app x)) (hasU ((gp).app x))).trans ?_
    change (gu.app x).kernel ≤ ((F q).app (gu.app x)).kernel ↔ _
    exact ⟨fun h => (plan_eq h).symm, fun e => by rw [e]⟩

  · refine (Band.shift_zero (inU ((gm).app x)) (hasF ((gp).app x))).trans ?_
    change ((F q).app (gu.app x)).kernel ≤ (gu.app x).kernel ↔ _
    exact ⟨plan_eq, fun e => by rw [e]⟩

end Change
end OAI.NumberTheory.Langlands.LatticeModifications.Two

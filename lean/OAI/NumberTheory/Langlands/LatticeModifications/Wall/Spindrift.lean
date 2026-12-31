module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Harbor
public import OAI.NumberTheory.Langlands.LatticeModifications.DirSpace.Contract
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ParcelProof

import OAI.NumberTheory.Langlands.HasRank.Spanning
import OAI.NumberTheory.Langlands.AG.Projective
import OAI.NumberTheory.Langlands.AG.SpaceScheme
import OAI.NumberTheory.Langlands.SpacePullback
import OAI.NumberTheory.Langlands.AG.SpaceResidue

/-!
-/

@[expose] public noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Spindrift

open Langlands
open Langlands.AG WP Space

lemma denseComp {k : Type} [Field k] {X Y Z : Space k} {i : X ⟶ Y} {j : Y ⟶ Z}
    (hi : DenseRange (ptMap i)) (hj : DenseRange (ptMap j)) : DenseRange (ptMap (i ≫ j)) :=
  (funext (ptMap_comp i j)).symm ▸ hj.comp hi (continuous_ptMap _)

lemma denseIso {k : Type} [Field k] {X Y : Space k} (i : X ⟶ Y) [IsIso i] : DenseRange (ptMap i) :=
  (ptHomeo (asIso i)).surjective.denseRange

section Density

variable {k : Type} [Field k] {X : Space k} {I : Type} [Finite I]
    (w : Weights I) {E : I → QC X} {n : I → ℕ}

lemma off_surj (h : ∀ i, (E i).HasRank (n i)) (pos : ∀ i, 0 < n i) :
    Function.Surjective (ptMap (offι w E ≫ π w E)) := by
  intro p
  induction p using Pt.inductionField with | point K p =>
  let A := CommAlgCat.of k K
  have : IsLocalRing A := inferInstanceAs (IsLocalRing K)
  have this (i) : ∃ v : (E i).obj p →ₗ[A] A, Function.Surjective v := by
    obtain ⟨b⟩ : Nonempty (Module.Basis (Fin (n i)) A ((E i).obj p)) :=
      HasRank.local_basis (by simpa using h i p)
    let j := (⟨0, pos i⟩ : Fin (n i))
    exact ⟨b.coord j, fun a => ⟨a • b j, by simp⟩⟩
  choose v hv using this
  exact ⟨point (X := (off E).space) ⟨affMk p v, (mem_off _).mpr hv⟩ ⊥, rfl⟩

lemma dense_offι [WP.API] (h : ∀ i, (E i).HasRank (n i)) (pos : ∀ i, 0 < n i) :
    Dense (Set.range (ptMap (offι w E))) := by
  intro p
  induction p using Pt.inductionField with | point K p =>
  let A := CommAlgCat.of k K
  let x := (π w E).app p
  let f := ofPoint x
  have : IrreducibleSpace (Spec A).Pt :=
    (ptSpec A).symm.surjective.irreducibleSpace (ptSpec A).symm.continuous
  have := (geometry w (E := pulled f E) (fun i => (h i).isBundle.pull f)).irreducible this
  let g := ptMap (WP.pullback w f E)

  have lift {q} (e : ptMap (π w E) q = point x ⊥) : q ∈ Set.range g := by
    rw [(WP.isPullback w f E).range_ptMap, range_ptMap_ofPoint]
    exact ⟨_, e.symm⟩
  obtain ⟨b, hb⟩ := off_surj w h pos (point x ⊥)
  rw [ptMap_comp] at hb
  obtain ⟨z, hz⟩ := lift (q := ptMap (offι w E) b) hb
  have d := ((openImm_offι w E).isOpen.preimage (continuous_ptMap _)).dense ⟨z, b, hz.symm⟩
  obtain ⟨z, hz⟩ := lift (ptMap_point (π w E) p ⊥)
  rw [← hz]
  exact closure_mono (Set.image_preimage_subset _ _)
    (image_closure_subset_closure_image (continuous_ptMap _) ⟨z, d z, rfl⟩)

include w in
lemma dense_off [WP.API] (h : ∀ i, (E i).HasRank (n i)) (pos : ∀ i, 0 < n i) :
    Dense (Set.range (ptMap (off E).ι)) := by
  refine ((dense_offι w h pos).preimage (openImm_affι w E).isOpenMap).mono ?_
  rintro p ⟨z, hz⟩
  exact ⟨z, (openImm_affι w E).injective ((ptMap_comp _ _ _).symm.trans hz)⟩

end Density
variable {R : Roster} (S : Shape R)

open Shape
def sockets : ((j : S.Panel) × S.Seat j) ≃ S.Rung :=
  (show _ ≃ ((i : R.I) × (S.profile i).SliceIdx) from
    ⟨fun p => ⟨p.1.1, p.1.2, p.2⟩, fun q => ⟨⟨q.1, q.2.1⟩, q.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩).trans rungEquiv

def embed : aff S.sailForms ⟶ R.unitFlat S.Rung where
  app {A} p := ((), fun r =>
    let s := (sockets S).symm r
    p.val.2.v s.1 (Pi.basisFun A _ s.2))
  naturality {A B} φ p := by
    refine Prod.ext rfl (funext fun r => ?_)
    let s := (sockets S).symm r
    refine Eq.trans ?_ (aff_map_v φ (p := p) rfl s.1 _)
    symm
    refine congrArg (((aff S.sailForms).map φ p).val.2.v s.1) ?_
    funext i
    change φ ((Pi.basisFun A _ s.2) i) = (Pi.basisFun B _ s.2) i
    by_cases h : i = s.2 <;> simp [h]

lemma embed_socket {A} (p : aff S.sailForms A) (j : S.Panel) (i : S.Seat j) :
    ((embed S).app p).2 (sockets S ⟨j, i⟩) = p.val.2.v j (Pi.basisFun A _ i) := by
  let v (s : (j : S.Panel) × S.Seat j) := p.val.2.v s.1 (Pi.basisFun A _ s.2)
  exact congrArg v ((sockets S).symm_apply_apply _)

instance : IsIso (embed S) := by
  refine (Space.isIso_iff_bijective _).mpr fun A => ⟨fun p q h => ?_, fun t => ?_⟩
  · rw [← affMk_eta p, ← affMk_eta q]
    refine congrArg (affMk (E := S.sailForms) ()) (funext fun j => ?_)
    refine (Pi.basisFun A (S.Seat j)).ext fun i => ?_
    rw [← embed_socket, ← embed_socket, h]
  · let v (j : S.Panel) (i : S.Seat j) := t.2 (sockets S ⟨j, i⟩)
    refine ⟨affMk () fun j => (Pi.basisFun A _).constr A (v j), Prod.ext rfl (funext fun r => ?_)⟩
    obtain ⟨⟨j, i⟩, rfl⟩ := (sockets S).surjective r
    rw [embed_socket]
    exact Module.Basis.constr_basis _ A (v j) i

abbrev rays := DirSpace.flares S.sailForms
abbrev Floe := aff (rays S)
abbrev swirl := (off (rays S)).space
abbrev dip : swirl S ⟶ Floe S := (off (rays S)).ι
abbrev xy := R.unitFlat S.Rung

variable {S} (f : Fan S)
abbrev Hull := DirSpace.peak f.w S.sailForms
abbrev inlet : Floe S ⟶ Hull f := affι f.w _
abbrev dock : swirl S ⟶ Hull f := offι f.w _
abbrev steer : Floe S ⟶ xy S :=
  DirSpace.contractAff f.w _ ≫ embed S
abbrev run : swirl S ⟶ xy S :=
  dip S ≫ steer f

lemma steer_coord {A} (p : Floe S A) (j : S.Panel) (i : S.Seat j) :
    ((steer f).app p).2 (toRung ⟨j.1, j.2, i⟩) =
      p.val.2.v j ((DirSpace.q _ j).app _ (Pi.single i 1)) := by
  rw [steer, comp_app]
  refine (embed_socket S _ j i).trans ?_
  rw [DirSpace.contractAff_v, Pi.basisFun_apply]

lemma run_factor :
    run f = DirSpace.contractOff f.w _ ≫ (off S.sailForms).ι ≫ embed S := rfl

lemma open_run : OpenImm (run f) := by
  rw [run_factor]
  exact .comp (.of_isIso _) ((openImm_off _).comp (.of_isIso _))

lemma swirl_pb :
    IsPullback (dip S) (𝟙 _) (steer f) (run f) := by

  let j := DirSpace.contractOff f.w S.sailForms
  have a : IsPullback (𝟙 _) (𝟙 _) j j := .of_horiz_isIso ⟨rfl⟩
  have b := (Arrow.off_aff_pb f.w (DirSpace.surjective_q S.sailForms)).flip
  have c : IsPullback (j ≫ (off _).ι) (𝟙 _) (embed S) (run f) :=
    .of_vert_isIso ⟨rfl⟩
  exact (a.paste_horiz b).paste_vert c

lemma raysLine (i) : (rays S i).HasRank 1 :=
  (DirSpace.O1 S.sailForms i).isLine

variable [WP.API]

lemma dense_dock : Dense (Set.range (ptMap (dock f))) :=
  dense_offι f.w raysLine (fun _ => Nat.one_pos)

lemma dense_run (pos : ∀ i, 0 < S.panelDim i) :
    Dense (Set.range (ptMap (run f))) := by
  rw [run_factor]
  have d := dense_off f.w S.rank_sail pos
  exact denseComp (denseIso _) (denseComp d (denseIso _))

variable [AmpleAPI] [Grass.API] [WP.NormalAPI]

lemma hullGood :
    ProjMap (toPt (Hull f)) ∧ ∃ d, PureDim (Hull f) d := by
  obtain ⟨h, L, _, a⟩ := ParcelProof.peakStuff f.w S.rank_sail
  exact ⟨⟨h.proper, L, a⟩, _, h.pure⟩

lemma steer_proj : ProjMap (steer f) := by
  have s := (geometry f.w fun i => (S.rank_sail i).isBundle).proper_π.separated
  have p : ProjMap (DirSpace.contract f.w S.sailForms) := .of_comp (hullGood f).1 s
  have q : IsPullback (𝟙 _) (steer f) (DirSpace.contractAff f.w _) (inv (embed S)) :=
    .of_horiz_isIso ⟨by simp [steer]⟩
  exact (p.base (DirSpace.aff_pb _ _).flip).base q

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Spindrift

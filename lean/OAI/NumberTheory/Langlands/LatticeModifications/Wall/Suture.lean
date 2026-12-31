module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TwoStage
import OAI.NumberTheory.Langlands.TwoStageGlue
import OAI.NumberTheory.Langlands.AG.SpaceOpen
import OAI.NumberTheory.Langlands.AG.Affine

/-!
# Suturing two-stage specializations

On a space with immersion diagonal, agreement at the generic and closed
points suffices. We use this to certify a *pair* of comparisons on a Deck,
gluing across the coarse residue.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Langlands

open _root_.CategoryTheory Langlands.AG Shape

open Space

section
variable {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y}
  {A K κ : CommAlgCat.{0} k}
  (σ : A ⟶ K) (ρ : A ⟶ κ)

private lemma closed_lift (h : ClosedImm f) (hin : Function.Injective σ)
    (y : Y A) (x : X K) (hx : f.app x = Y.map σ y) :
    ∃ z, f.app z = y := by
  obtain ⟨B,φ,i,pb⟩ := h.affine.exists_sq (ofPoint y)
  obtain ⟨w,-,hw⟩ := pb.exists_app x σ hx
  change φ ≫ w = σ at hw
  change B ⟶ K at w
  have a : Function.Injective φ :=
    Function.Injective.of_comp (f := w) (show Function.Injective (φ ≫ w) from hw.symm ▸ hin)
  let e := AlgEquiv.ofBijective φ.hom ⟨a, h.ring pb⟩
  let z := CommAlgCat.ofHom e.symm.toAlgHom
  have hz : φ ≫ z = 𝟙 _ := by ext x; exact e.symm_apply_apply x
  refine ⟨i.app z, ?_⟩
  erw [pb.w_app]
  change Y.map (φ ≫ z) y = _
  rw [hz, Space.map_id]

private lemma immune [IsLocalRing A] [IsLocalRing κ] (loc : IsLocalHom ρ.hom.toRingHom)
    (h : Immersion f) (hin : Function.Injective σ) (y : Y A)
    (gen : ∃ x, f.app x = Y.map σ y) (sp : ∃ x, f.app x = Y.map ρ y) :
    ∃ z, f.app z = y := by
  obtain ⟨W,i,j,hi,hj,rfl⟩ := h
  obtain ⟨x,hx⟩ := gen
  obtain ⟨u,hu⟩ := sp
  obtain ⟨z,hz⟩ := hj.exists_lift_localRing y (by
    refine ⟨point (i.app u) (IsLocalRing.closedPoint κ), ?_⟩
    change j.app (i.app u) = _ at hu
    rw [ptMap_point, hu, point_map]
    exact congrArg (point y) (IsLocalRing.comap_closedPoint ρ.hom.toRingHom))
  obtain ⟨a,ha⟩ := closed_lift σ hi hin z x (by
    apply (mono_iff_injective j).mp hj.mono K
    rw [j.naturality, hz]
    exact hx)
  exact ⟨a, (congrArg j.app ha).trans hz⟩

private lemma equal_diagonal {x y : X A} (he : f.app x = f.app y)
    (lift : ∃ z, (diagonal f).app z = ⟨(x,y),he⟩) :
    x = y := by
  obtain ⟨z,h⟩ := lift
  have e : (z,z) = (x,y) := congrArg Subtype.val h
  exact (Prod.mk.inj e).1.symm.trans (Prod.mk.inj e).2

private lemma match_layer [IsLocalRing A] [IsLocalRing κ] (loc : IsLocalHom ρ.hom.toRingHom)
    (h : Immersion (diagonal f)) (hin : Function.Injective σ) {x y : X A}
    (he : f.app x = f.app y)
    (gen : X.map σ x = X.map σ y) (sp : X.map ρ x = X.map ρ y) :
    x = y :=
  equal_diagonal he (immune σ ρ loc h hin _
    ⟨_, Subtype.ext (Prod.ext rfl gen)⟩
    ⟨_, Subtype.ext (Prod.ext rfl sp)⟩)

private lemma match_sep (h : Separated f) (hin : Function.Injective σ) {x y : X A}
    (he : f.app x = f.app y) (gen : X.map σ x = X.map σ y) :
    x = y :=
  equal_diagonal he (closed_lift σ h.diagonal hin _ _ (Subtype.ext (Prod.ext rfl gen)))

end

private lemma meadowInj {G : Ground} {σ : Type} {A B : G.Alg} [PerfectRing A G.p]
    (φ : A ⟶ B) (hin : Function.Injective φ) :
    Function.Injective ((G.meadow σ).map φ) := by
  intro x y h
  funext i
  apply (ConcreteCategory.bijective_of_isIso (core.proj G.p A)).1
  apply hin
  change (core.proj G.p A ≫ φ) _ = (core.proj G.p A ≫ φ) _
  rw [← core.map_proj]
  exact congrArg (core.proj G.p B) (congrFun h i)

namespace Deck

open scoped Ultra
open CommAlgCat (ofHom)

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  {O : Layer S} {σ : Type} {Y : Deck O σ} {I : Type} {Δ : UFrame I}

private theorem recover (hv : Y.Valid)
    {x y : Y.space (CommAlgCat.of R.k (F.V Δ))}
    (gen : Y.space.map (ofHom (F.vIn Δ)) x = Y.space.map (ofHom (F.vIn Δ)) y)
    (cl : O.space.map (ofHom (F.vRes Δ)) (Y.map.app x) =
      O.space.map (ofHom (F.vRes Δ)) (Y.map.app y)) : x = y := by
  let : PerfectRing (F.V Δ) R.p := (F.v_vClosed Δ).perfect _
  let : IsLocalRing (F.V Δ) := (F.v_vClosed Δ).isLocal
  refine match_sep _ hv.proper.separated (F.vIn_injective Δ) (Prod.ext ?_ ?_) gen
  · change Y.map.app x = Y.map.app y
    refine match_layer (ofHom (F.vIn Δ)) _ ?_
      hv.layer.charted.diagonal (F.vIn_injective Δ) (Subsingleton.elim _ _) ?_ cl
    · exact ⟨fun _ => isUnit_map_iff (F.vRes Δ) _ |>.mp⟩
    · rw [← Y.map.naturality, ← Y.map.naturality, gen]
  · change Y.vec.app x = Y.vec.app y
    apply meadowInj (ofHom (F.vIn Δ)) (F.vIn_injective Δ)
    rw [← Y.vec.naturality, ← Y.vec.naturality, gen]

theorem Valid.suture (hv : Y.Valid) (T : TwoStage F Δ)
    (hex : ∀ p : Y.space.Pt, ∃ (A : _) (x : Y.space A),
      Etale (ofPoint x) ∧ p ∈ Set.range (point x))
    (actual : Y.space (CommAlgCat.of R.k (F.V Δ)))
    (coarse : Y.space (CommAlgCat.of R.k T.W)) (sat : Y.space (CommAlgCat.of R.k T.O))
    (compat : Y.space.map (ofHom T.spec) coarse = Y.space.map (ofHom T.frac) sat)
    (gen : Y.space.map (ofHom (F.vIn Δ)) actual = Y.space.map (ofHom T.generic) coarse)
    (cl : O.space.map (ofHom (F.vRes Δ)) (Y.map.app actual) =
      O.space.map (ofHom T.residue) (Y.map.app sat)) :
    Y.space.map (ofHom T.coarsen) actual = coarse ∧ Y.space.map (ofHom T.reduce) actual = sat := by
  obtain ⟨w,rfl,rfl⟩ := T.glue hex coarse sat compat
  suffices actual = w by subst w; exact ⟨rfl,rfl⟩
  apply recover hv
  · rw [gen, ← Y.space.map_comp]
    congr 2; ext; exact T.coarsen_eq _
  · rw [cl, Y.map.naturality, ← O.space.map_comp]
    congr 2; ext; exact T.residue_reduce _

end Deck
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

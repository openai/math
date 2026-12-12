module

public import OAI.NumberTheory.Transcendence.Geo.Point.CartNat
public import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
public import OAI.NumberTheory.Transcendence.Geo.Point.Density

/-!
# Projective models of finite diagrams

Main theorem: along a quasi-compact flat mono of bases, we can extend
finite diagrams of projective schemes to diagrams of projective models.
We can simultaneously extend prescribed morphisms to projective schemes.
To separate out the projective-space API dependency, these theorems take
a typeclass argument saying projectivity is closed under composition
and identities.

Proof: embed each vertex in projective space; take closure keeping
track of coordinates of all the images along outgoing arrows, as well
as its own. The outgoing-arrow coordinates are the reason arrows
extend between closures.

We package the bookkeeping of compatible embeddings using the preorder
of "placements" (maps into projective schemes over the new base;
we do not assume an embedding).
-/

noncomputable section

namespace AlgebraicGeometry.SFT
open CategoryTheory Limits

variable {J : Type*} [Category* J]
variable {S T : Scheme.{0}} {u : S ⟶ T}

section

private structure Place (u : S ⟶ T) (A : SFT S) where
  tgt : SFT T
  proj : IsProjective tgt.π
  map : A.X ⟶ tgt.X
  over : map ≫ tgt.π = A.π ≫ u

namespace Place

variable {A B : SFT S}

private instance : Preorder (Place u A) where
  le x y := ∃ p : y.tgt ⟶ x.tgt, y.map ≫ p.hom = x.map
  le_refl _ := ⟨𝟙 _, Category.comp_id _⟩
  le_trans := by
    rintro x y z ⟨p, hp⟩ ⟨q, hq⟩
    exact ⟨q ≫ p, by rw [comp_hom, ← Category.assoc, hq, hp]⟩

@[implicit_reducible]
private def pre (x : Place u A) (f : B ⟶ A) : Place u B where
  tgt := x.tgt
  proj := x.proj
  map := f.hom ≫ x.map
  over := by rw [Category.assoc, x.over, Hom.over_assoc]

private lemma pre_id (x : Place u A) : x.pre (𝟙 _) = x := by cases x; simp [pre]

private lemma pre_pre {C : SFT S} (x : Place u A) (f : B ⟶ A) (g : C ⟶ B) :
    (x.pre f).pre g = x.pre (g ≫ f) := by simp [pre]

section
variable [MorphismProperty.IsMultiplicative @IsProjective]

set_option backward.isDefEq.respectTransparency false in
private def low (u : S ⟶ T) (A : SFT S) : Place u A where
  tgt := base T
  proj := MorphismProperty.id_mem (@IsProjective) _
  map := A.π ≫ u
  over := Category.comp_id _

private lemma low_pre_le (f : B ⟶ A) (y : Place u B) : (low u A).pre f ≤ y :=
  ⟨y.tgt.toBase, y.over.trans (f.over_assoc u).symm⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- Combine two placements by taking target product. -/
private lemma merge (x y : Place u A) :
    ∃ v : Place u A, x ≤ v ∧ y ≤ v ∧
      ∀ {B : SFT S} (f : B ⟶ A) (z : Place u B),
        x.pre f ≤ z → y.pre f ≤ z → v.pre f ≤ z := by
  let L := x.tgt.prod y.tgt
  let b := prod_pb x.tgt y.tgt
  have proj : IsProjective L.π :=
    MorphismProperty.comp_mem (@IsProjective) _ _
      (IsProjective.of_isPullback b.flip y.proj) x.proj
  obtain ⟨g, h₁, h₂⟩ := b.exists_lift x.map y.map (x.over.trans y.over.symm)
  have hg : g ≫ L.π = A.π ≫ u := by
    rw [← (fst x.tgt y.tgt).over, ← Category.assoc, h₁, x.over]
  refine ⟨⟨L, proj, g, hg⟩, ⟨fst _ _, h₁⟩, ⟨snd _ _, h₂⟩, ?_⟩
  rintro B f z ⟨p : z.tgt ⟶ x.tgt, hp⟩ ⟨q : z.tgt ⟶ y.tgt, hq⟩
  refine ⟨pair p q, ?_⟩
  change z.map ≫ (pair p q).hom = f.hom ≫ g
  apply b.hom_ext
  · rw [Category.assoc, ← comp_hom, pair_fst, Category.assoc, h₁]; exact hp
  · rw [Category.assoc, ← comp_hom, pair_snd, Category.assoc, h₂]; exact hq

private lemma merge_all {I : Type*} [Finite I] (x : I → Place u A) :
    ∃ v : Place u A, (∀ i, x i ≤ v) ∧
      ∀ {B : SFT S} (f : B ⟶ A) (z : Place u B),
        (∀ i, (x i).pre f ≤ z) → v.pre f ≤ z := by
  classical
  let := Fintype.ofFinite I
  suffices ∀ s : Finset I, ∃ v : Place u A, (∀ i ∈ s, x i ≤ v) ∧
      ∀ {B : SFT S} (f : B ⟶ A) (z : Place u B),
        (∀ i ∈ s, (x i).pre f ≤ z) → v.pre f ≤ z by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨low .., by simp, fun f z _ => low_pre_le f z⟩
  | @insert i s _ ih =>
    simp only [Finset.forall_mem_insert]
    obtain ⟨v, hv, H⟩ := ih
    obtain ⟨w, hi, hl, G⟩ := merge (x i) v
    exact ⟨w, ⟨hi, fun j h => (hv j h).trans hl⟩, fun f z h => G f z h.1 (H f z h.2)⟩

end

/--
Replace a placement by closure. Any dense placement dominating the old one
will also dominate this.
-/
private lemma close (x : Place u A) :
    ∃ y : Place u A, x ≤ y ∧ IsSchemeTheoreticallyDominant y.map ∧
      ∀ {B : SFT S} (f : B ⟶ A) (z : Place u B),
        IsSchemeTheoreticallyDominant z.map → x.pre f ≤ z → y.pre f ≤ z := by
  have := x.proj
  have proj := IsProjective.comp_isClosedImmersion x.map.imageι x.tgt.π
  have := IsProjective.isProper (x.map.imageι ≫ x.tgt.π)
  have : IsSFT (x.map.imageι ≫ x.tgt.π) := {}
  let Y : SFT T := ⟨_, x.map.imageι ≫ x.tgt.π⟩
  refine ⟨⟨Y, proj, x.map.toImage, x.map.toImage_imageι_assoc _ |>.trans x.over⟩,
    ⟨⟨x.map.imageι, rfl⟩, x.map.toImage_imageι⟩, ?_, ?_⟩
  · exact inferInstanceAs (IsSchemeTheoreticallyDominant x.map.toImage)
  rintro B f z hz ⟨p : z.tgt ⟶ x.tgt, hp⟩
  have hp' : z.map ≫ p.hom = (f.hom ≫ x.map.toImage) ≫ x.map.imageι := by
    rw [Category.assoc, x.map.toImage_imageι]; exact hp
  obtain ⟨l, hl⟩ := IsSchemeTheoreticallyDominant.exists_lift _ _ _ _ hp'
  have hl' : l ≫ x.map.imageι ≫ x.tgt.π = z.tgt.π := by
    rw [← Category.assoc, hl, p.over]
  refine ⟨⟨l, hl'⟩, ?_⟩
  change z.map ≫ l = f.hom ≫ x.map.toImage
  rw [← cancel_mono x.map.imageι, Category.assoc, hl, hp']

/-- Realize a projective-space coordinate. -/
private lemma from_coordinate {ι : Type} [Finite ι] (u : S ⟶ T) (g : A.X ⟶ PSpace ι) :
    ∃ (x : Place u A) (g' : x.tgt.X ⟶ PSpace ι), x.map ≫ g' = g := by
  have : IsSFT (prod.fst : T ⨯ PSpace ι ⟶ T) := {}
  have proj : IsProjective (prod.fst : T ⨯ PSpace ι ⟶ T) :=
    ⟨ι, inferInstance, prod.snd, by rw [prod.lift_fst_snd]; infer_instance⟩
  exact ⟨⟨⟨T ⨯ PSpace ι, prod.fst⟩, proj, prod.lift (A.π ≫ u) g, prod.lift_fst ..⟩,
    prod.snd, prod.lift_snd ..⟩

/--
Using a projective embedding, choose a placement big enough to ensure
any dense refinement is a model.
-/
private lemma detector (u : S ⟶ T) [Flat u] [Mono u] [QuasiCompact u]
    (h : IsProjective A.π) :
    ∃ x : Place u A, ∀ y : Place u A, x ≤ y →
      IsSchemeTheoreticallyDominant y.map → IsPullback y.map A.π y.tgt.π u := by
  obtain ⟨ι, _, g, hg⟩ := h.embedding
  obtain ⟨x, j, hj⟩ := from_coordinate u g
  use x
  rintro y ⟨p, hp⟩ hd
  have : QuasiCompact (y.map ≫ y.tgt.π) := by rw [y.over]; infer_instance
  have := QuasiCompact.of_comp y.map y.tgt.π
  apply IsSchemeTheoreticallyDominant.isPullback_of_lift_closed _ _ _ _ y.over
  refine IsClosedImmersion.of_comp_sep _
    (prod.lift (pullback.snd _ _) (pullback.fst _ _ ≫ p.hom ≫ j))
    (pullback.snd _ _) prod.fst (prod.lift_fst ..) ?_
  rw [prod.comp_lift, pullback.lift_snd, pullback.lift_fst_assoc, ← Category.assoc, hp, hj]
  exact hg

variable [MorphismProperty.IsMultiplicative @IsProjective]
  [Finite J] [∀ i j : J, Finite (i ⟶ j)] {F : J ⥤ SFT S}

/--
Given arbitrary placements of the objects, refine them to a compatible
family of dense placements.
-/
private lemma compatible (x : ∀ i, Place u (F.obj i)) :
    ∃ y : ∀ i, Place u (F.obj i),
      (∀ i, x i ≤ y i) ∧
      (∀ i, IsSchemeTheoreticallyDominant (y i).map) ∧
      ∀ {i j} (f : i ⟶ j), (y j).pre (F.map f) ≤ y i := by
  choose v hv Hv using fun i =>
    merge_all (fun t : (j : J) × (i ⟶ j) => (x t.1).pre (F.map t.2))
  choose y hy hd Hy using fun i => close (v i)
  have bound {i j} (f : i ⟶ j) : (x j).pre (F.map f) ≤ y i :=
    (hv i ⟨j, f⟩).trans (hy i)
  refine ⟨y, fun i => by simpa [pre_id] using bound (𝟙 i), hd, ?_⟩
  intro i j f
  refine Hy j _ _ (hd i) (Hv j _ _ ?_)
  rintro ⟨k, g⟩
  simpa [pre_pre] using bound (f ≫ g)

private lemma model [Flat u] [Mono u] [QuasiCompact u]
    (h : ∀ i, IsProjective (F.obj i).π) (x : ∀ i, Place u (F.obj i)) :
    ∃ (G : J ⥤ SFT T) (a : CartNat u F G),
      (∀ i, IsProjective (G.obj i).π) ∧
      (∀ i, IsSchemeTheoreticallyDominant (a.app i).hom) ∧
      ∀ i, ∃ p : G.obj i ⟶ (x i).tgt, (a.app i).hom ≫ p.hom = (x i).map := by
  choose d Hd using fun i => detector u (h i)
  choose z hx hz _ using fun i => merge (x i) (d i)
  obtain ⟨y, hy, hd, hmap⟩ := compatible z
  change ∀ {i j} (f : i ⟶ j),
    ∃ p : (y i).tgt ⟶ (y j).tgt,
      (y i).map ≫ p.hom = (F.map f).hom ≫ (y j).map at hmap
  choose p hp using @hmap
  have ext' {i j} (g g' : (y i).tgt ⟶ (y j).tgt)
      (e : (y i).map ≫ g.hom = (y i).map ≫ g'.hom) : g = g' :=
    Hom.ext (IsSchemeTheoreticallyDominant.ext (y j).tgt.π
      (g.over.trans g'.over.symm) _ e)
  let G : J ⥤ SFT T := {
    obj i := (y i).tgt
    map f := p f
    map_id _ := ext' _ _ (by simp [hp])
    map_comp f g := ext' _ _ (by
      rw [comp_hom, ← Category.assoc, hp, hp, F.map_comp, comp_hom,
        Category.assoc, Category.assoc, hp])
  }
  let a : CartNat u F G := {
    app i := ⟨(y i).map, Hd i (y i) ((hz i).trans (hy i)) (hd i)⟩
    comm f := (hp f).symm
  }
  exact ⟨G, a, fun i => (y i).proj, hd, fun i => (hx i).trans (hy i)⟩

end Place
end

public section
variable [MorphismProperty.IsMultiplicative @IsProjective]
variable [Finite J] [∀ i j : J, Finite (i ⟶ j)]

section
variable (F : J ⥤ SFT S) (hF : ∀ i, IsProjective (F.obj i).π)
  (u : S ⟶ T) [Flat u] [Mono u] [QuasiCompact u]
include hF

/--
Extension of a finite projective diagram along a quasi-compact flat
monomorphism of bases.
-/
theorem exists_projective_model :
    ∃ (G : J ⥤ SFT T) (a : CartNat u F G),
      (∀ i, IsProjective (G.obj i).π) ∧
      ∀ i, IsSchemeTheoreticallyDominant (a.app i).hom := by
  obtain ⟨G, a, hp, hd, -⟩ := Place.model hF (fun _ => Place.low u _)
  exact ⟨G, a, hp, hd⟩

/-- Variant extending individual maps. -/
theorem exists_projective_model_maps
    (Z : J → SFT T) (hZ : ∀ i, IsProjective (Z i).π)
    (g : ∀ i, (F.obj i).X ⟶ (Z i).X) (hg : ∀ i, g i ≫ (Z i).π = (F.obj i).π ≫ u) :
    ∃ (G : J ⥤ SFT T) (a : CartNat u F G),
      (∀ i, IsProjective (G.obj i).π) ∧
      (∀ i, IsSchemeTheoreticallyDominant (a.app i).hom) ∧
      ∀ i, ∃ p : G.obj i ⟶ Z i, (a.app i).hom ≫ p.hom = g i :=
  Place.model hF (fun i => ⟨Z i, hZ i, g i, hg i⟩)

/-- Variant extending a coordinate. -/
theorem exists_projective_model_coordinate {ι : Type} [Finite ι]
    (g : ∀ i, (F.obj i).X ⟶ PSpace ι) :
    ∃ (G : J ⥤ SFT T) (a : CartNat u F G),
      (∀ i, IsProjective (G.obj i).π) ∧
      (∀ i, IsSchemeTheoreticallyDominant (a.app i).hom) ∧
      ∀ i, ∃ g' : (G.obj i).X ⟶ PSpace ι, (a.app i).hom ≫ g' = g i := by
  choose x g' hg' using fun i => Place.from_coordinate u (g i)
  obtain ⟨G, a, hp, hd, H⟩ := Place.model hF x
  refine ⟨G, a, hp, hd, fun i => ?_⟩
  obtain ⟨p, h⟩ := H i
  exact ⟨p.hom ≫ g' i, by rw [← Category.assoc, h, hg']⟩

/--
Extension simultaneously tracking a family of maps to another
projective diagram over the new base (or a further base). When they
form a natural transformation the extensions do too.
-/
theorem exists_projective_model_over
    {V : Scheme.{0}} (v : T ⟶ V) (H : J ⥤ SFT V) (hH : ∀ i, IsProjective (H.obj i).π)
    (g : ∀ i, (F.obj i).X ⟶ (H.obj i).X)
    (hg : ∀ i, g i ≫ (H.obj i).π = (F.obj i).π ≫ u ≫ v) :
    ∃ (G : J ⥤ SFT T) (a : CartNat u F G)
      (r : ∀ i, (G.obj i).X ⟶ (H.obj i).X),
      (∀ i, IsProjective (G.obj i).π) ∧
      (∀ i, IsSchemeTheoreticallyDominant (a.app i).hom) ∧
      (∀ i, (a.app i).hom ≫ r i = g i) ∧
      (∀ i, r i ≫ (H.obj i).π = (G.obj i).π ≫ v) ∧
      ∀ {i j} (f : i ⟶ j),
        (F.map f).hom ≫ g j = g i ≫ (H.map f).hom →
        (G.map f).hom ≫ r j = r i ≫ (H.map f).hom := by
  let x (i) : Place u (F.obj i) :=
    ⟨⟨_, pullback.snd (H.obj i).π v⟩,
      IsProjective.of_isPullback (.of_hasPullback ..) (hH i),
      pullback.lift (g i) ((F.obj i).π ≫ u) (by rw [hg, Category.assoc]),
      pullback.lift_snd ..⟩
  obtain ⟨G, a, hp, hd, hx⟩ := Place.model hF x
  choose p h using hx
  let r (i) := (p i).hom ≫ pullback.fst (H.obj i).π v
  have hr (i) : (a.app i).hom ≫ r i = g i := by
    dsimp only [r]
    rw [← Category.assoc, h]
    exact pullback.lift_fst ..
  have hw (i) : r i ≫ (H.obj i).π = (G.obj i).π ≫ v := by
    dsimp only [r]
    rw [Category.assoc, pullback.condition]
    exact (p i).over_assoc _
  refine ⟨G, a, r, hp, hd, hr, hw, ?_⟩
  intro i j f e
  refine IsSchemeTheoreticallyDominant.ext (H.obj j).π ?_ (a.app i).hom ?_
  · simp [hw]
  · rw [← a.naturality_assoc, hr, e, ← Category.assoc, hr]

end
end
end AlgebraicGeometry.SFT

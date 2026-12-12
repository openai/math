module

public import OAI.NumberTheory.Transcendence.Deep.Weil.NodeSpec
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.Affine.Graph
import OAI.NumberTheory.Transcendence.Geo.Point.Limits
import OAI.NumberTheory.Transcendence.Geo.Affine.Excision

/-!
# Union square for a pencil

Formal construction of `Setup` given a smooth closed pencil `Y` with
affine complement, and resolution data for the relative self-product `Z`.

In `X × L × X` the two preimages of `Y` are closed copies of `Y × X`;
`Z` is their intersection. The union has affine complement, since the
complement is itself a fiber product over `L` of two affines and `L`
is separated.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Deep.Weil.Pencil

private lemma affine_pullback {S W X Y Z : Scheme.{0}} [IsAffine S]
    (π : Z ⟶ S) [IsSeparated π]
    {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a b f g) {U : X.Opens} {V : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    IsAffineOpen (a ⁻¹ᵁ U ⊓ b ⁻¹ᵁ V) := by
  have : IsAffine U.toScheme := hU
  have : IsAffineHom (U.ι ≫ f) := .of_comp _ π
  have : IsAffineHom ((a ⁻¹ᵁ U).ι ≫ b) :=
    MorphismProperty.of_isPullback ((isPullback_morphismRestrict a U).paste_vert h)
      (by assumption)
  have := (hV.preimage ((a ⁻¹ᵁ U).ι ≫ b)).image_of_isOpenImmersion (a ⁻¹ᵁ U).ι
  rwa [Scheme.Hom.comp_preimage, Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Opens.opensRange_ι] at this

private lemma cross_square {C : Type*} [Category* C]
    {A D L B Y Z : C} {r s : A ⟶ D} {g : D ⟶ L} {i : Y ⟶ D}
    {f : B ⟶ Y} {j k : B ⟶ A} {p q : Z ⟶ Y}
    (hrs : IsPullback r s g g)
    (hj : IsPullback f j i r) (hk : IsPullback f k i s)
    (hpq : IsPullback p q (i ≫ g) (i ≫ g)) :
    ∃ a b, IsPullback (P := Z) a b j k := by
  have h := hj.paste_vert hrs
  let a := h.lift p (q ≫ i) (hpq.w.trans (Category.assoc ..).symm)
  have h' : IsPullback q a i (j ≫ s) :=
    .of_bot (by rw [h.lift_fst]; exact hpq.flip) (h.lift_snd ..).symm h.flip
  let b := hk.lift q (a ≫ j) (h'.w.trans (Category.assoc ..).symm)
  exact ⟨a, b, .of_bot (by rw [hk.lift_fst]; exact h'.flip)
    (hk.lift_snd ..).symm hk.flip⟩

open SFT

section
variable {S : Scheme.{0}} {A D L B Y Z : SFT S}

private lemma union_square [IsAffine S]
    {i : Y ⟶ D} (cut : AffineCut i)
    {r s : A ⟶ D} {g : D ⟶ L}
    {f : B ⟶ Y} {j k : B ⟶ A} {p q : Z ⟶ Y}
    (hrs : IsPullback r s g g)
    (hj : IsPullback f j i r) (hk : IsPullback f k i s)
    (hpq : IsPullback p q (i ≫ g) (i ≫ g)) :
    ∃ (U : SFT S) (u : U ⟶ A) (v w : B ⟶ U) (a b : Z ⟶ B),
      AffineCut u ∧ IsProperExcision v.hom w.hom ∧ IsPullback a b v w := by
  have := cut.closed
  have : IsClosedImmersion j.hom :=
    MorphismProperty.of_isPullback (isPullback_hom hj) this
  have : IsClosedImmersion k.hom :=
    MorphismProperty.of_isPullback (isPullback_hom hk) cut.closed
  obtain ⟨a,b,hab⟩ := cross_square hrs hj hk hpq
  obtain ⟨U,v,w,u,hu,rfl,rfl,h⟩ := exists_union j k
  refine ⟨U,u,v,w,a,b,⟨hu, ?_⟩, ?_, ?_⟩
  case refine_2 =>
    have := isClosedImmersion_of_comp v u (by assumption)
    have := isClosedImmersion_of_comp w u (by assumption)
    exact .of_closed_cover _ _ h
  case refine_3 =>
    have := mono_of_hom u
    refine .of_right ?_ ?_ (.of_horiz_isIso_mono (fst := 𝟙 B) (g := u) ⟨Category.id_comp _⟩)
    · simpa
    · rw [← cancel_mono u, Category.assoc, Category.assoc, hab.w]
  have e : (Set.range u.hom) =
      r.hom ⁻¹' Set.range i.hom ∪ s.hom ⁻¹' Set.range i.hom := by
    have ej : Set.range (v ≫ u).hom = r.hom ⁻¹' Set.range i.hom := by
      simpa only [Set.preimage_univ, Set.image_univ] using
        Scheme.image_preimage_eq_of_isPullback (isPullback_hom hj) Set.univ
    have ek : Set.range (w ≫ u).hom = s.hom ⁻¹' Set.range i.hom := by
      simpa only [Set.preimage_univ, Set.image_univ] using
        Scheme.image_preimage_eq_of_isPullback (isPullback_hom hk) Set.univ
    have h' : Set.range v.hom ∪ Set.range w.hom = Set.univ := Set.eq_univ_of_forall h
    rw [← ej, ← ek]
    change _ = Set.range (u.hom ∘ v.hom) ∪ Set.range (u.hom ∘ w.hom)
    rw [Set.range_comp, Set.range_comp, ← Set.image_union, h', Set.image_univ]
  convert! affine_pullback L.π (isPullback_hom hrs) cut.affine cut.affine
  apply SetLike.coe_injective
  change (u.hom.ker.support : Set A.X)ᶜ =
    (r.hom ⁻¹' (i.hom.ker.support : Set D.X))ᶜ ∩ (s.hom ⁻¹' (i.hom.ker.support : Set D.X))ᶜ
  rw [Scheme.Hom.support_ker, Scheme.Hom.support_ker,
    u.hom.isClosedEmbedding.isClosed_range.closure_eq,
    i.hom.isClosedEmbedding.isClosed_range.closure_eq, e, Set.compl_union]

private lemma cross_pb (f : Y ⟶ L) (X : SFT S) :
    IsPullback (fst Y X) (pair (snd Y X) (fst Y X ≫ f)) f (snd X L) := by
  refine .mk' (pair_snd ..).symm ?_ ?_
  · intro _ _ _ h k
    exact prod_ext h (by simpa using k =≫ fst X L)
  · intro _ a b e
    exact ⟨pair a (b ≫ fst _ _), pair_fst .., prod_ext (by simp) (by simpa)⟩

private lemma union_exists {X : SFT S} [IsAffine S]
    {i : Y ⟶ X.prod L} (cut : AffineCut i) {p q : Z ⟶ Y}
    (hpq : IsPullback p q (i ≫ snd _ _) (i ≫ snd _ _)) :
    ∃ (U : SFT S) (u : U ⟶ (X.prod L).prod X) (v w : Y.prod X ⟶ U) (a b : Z ⟶ Y.prod X),
      AffineCut u ∧ IsProperExcision v.hom w.hom ∧ IsPullback a b v w := by
  have h := cross_pb (snd X L) X
  have h' := cross_pb (i ≫ snd _ _) X
  have e := (Category.assoc ..).trans h'.w
  let k := h.flip.lift _ _ e
  refine union_square (k := k) cut h (isPullback_of_hom (isPullback_prodMap_id i X).flip) ?_ hpq
  exact .of_bot (by rw [h.flip.lift_snd]; exact h') (h.flip.lift_fst ..).symm h.flip

theorem _root_.AlgebraicGeometry.SFT.AffineCut.projective {i : Y ⟶ D}
    (cut : AffineCut i) [IsProjective D.π] : IsProjective Y.π := by
  have := cut.closed
  have := IsProjective.of_isClosedImmersion i.hom
  rw [← i.over]
  infer_instance

lemma projective_product (X Y : SFT S) [IsProjective X.π] [IsProjective Y.π] :
    IsProjective (X.prod Y).π := by
  have : IsProjective (X.fst Y).hom :=
    MorphismProperty.of_isPullback (prod_pb X Y).flip inferInstance
  rw [← (X.fst Y).over]
  infer_instance

end

theorem exists_setup_of_pencil {R : Type} [CommRing R]
    {X Y Z : SchFT R} {d : ℕ}
    [IsProjective X.π] [Smooth Y.π] [IsProjective Z.π]
    {i : Y ⟶ X.prod (Line R)} (cut : AffineCut i)
    (dim : ∀ y : Y.X, Y.π.rdim y = d)
    {p q : Z ⟶ Y} (product : IsPullback p q (i ≫ snd _ _) (i ≫ snd _ _))
    (g : Resolution Z d) :
    Nonempty (Setup X d) := by
  obtain ⟨U,iU,u₁,u₂,l₁,l₂,cutU,exc,pb⟩ := union_exists cut product
  have := projective_product X (Line R)
  have := projective_product (X.prod (Line R)) X
  exact ⟨{ g with
    Y := Y
    Z := Z
    U := U
    projY := cut.projective
    projZ := inferInstance
    projU := cutU.projective
    smoothY := inferInstance
    dimY := dim
    iY := i
    cutY := cut
    iU := iU
    cutU := cutU
    f := i ≫ snd _ _
    p₁ := p
    p₂ := q
    product := isPullback_hom product
    l₁ := l₁
    l₂ := l₂
    u₁ := u₁
    u₂ := u₂
    union_pb := isPullback_hom pb
    union_exc := exc }⟩

end OAI.NumberTheory.Transcendence.Deep.Weil.Pencil

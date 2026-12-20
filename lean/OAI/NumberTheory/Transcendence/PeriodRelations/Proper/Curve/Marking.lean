module
public import OAI.NumberTheory.Transcendence.PeriodRelations.Proper.Curve.Ample
public import OAI.NumberTheory.Transcendence.PeriodRelations.Proper.Spread
public import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleProper
import OAI.NumberTheory.Transcendence.Geo.Ideal.Line
import OAI.NumberTheory.Transcendence.Geo.Limit.SNC
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.NumberTheory.Transcendence.Geo.Limit.Examples

/-!
## Marked proper smooth relative curves

Disjoint sections are SNC. Each single section is ample for the curve
over a local ring with connected closed fiber. We deduce projectivity
in the pointed case, and affineness after removing any finite nonempty
family of markings (not necessarily disjoint).
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry IsLocalRing Filter

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Proper.Curve

attribute [local instance] smoothOfRelativeDimension_isStableUnderBaseChange

open Scheme IdealSheafData

variable {X S : Scheme.{0}} {ι : Type*} [Finite ι]

section SNC

variable (f : X ⟶ S) [SmoothOfRelativeDimension 1 f]

/-- Any disjoint closed subschemes étale over the base form a
relative SNC divisor. -/
public theorem snc_etale {Z : ι → Scheme.{0}} (z : ∀ i, Z i ⟶ X)
    [∀ i, IsClosedImmersion (z i)] [∀ i, Etale (z i ≫ f)]
    (disj : Pairwise (Function.onFun Disjoint (fun i => Set.range (z i)))) :
    f.SNC (fun i => (z i).ker) := by
  obtain ⟨sm, dim⟩ := Hom.smoothOfRelativeDimension_iff_rdim.mp
    (inferInstance : SmoothOfRelativeDimension 1 f)
  have hz (i) := Hom.smoothIdeal_ker_iff.mpr
    (show Smooth (z i ≫ f) ∧ _ from ⟨inferInstance,fun _ => f.smoothAt _⟩)
  have ran (i) := (z i).support_ker.trans (z i).isClosedEmbedding.isClosed_range.closure_eq
  rw [Hom.snc_iff]
  intro x
  by_cases h : ∃ i, x ∈ Set.range (z i)
  swap
  · exact .of_inactive (fun i hi => h ⟨i,(ran i).le hi⟩) (f.smoothAt x)
  obtain ⟨i,p,rfl⟩ := h
  have c := ((z i ≫ f).smoothAt p).exists_coord_closed (f.smoothAt _)
  rw [dim, Hom.rdim_of_etale, Nat.sub_zero] at c
  obtain ⟨t,ht,eq⟩ := c
  have uniq (j) (h : z i p ∈ (z j).ker.support) : j = i :=
    not_ne_iff.mp fun ne =>
      (Set.disjoint_left.mp (disj ne)) ((ran j).le h) (Set.mem_range_self p)
  refine .of_coord (fun j => (hz j).fg.fgAt _) ht (e := fun _ => 0) ?_ ?_
  · exact fun j k _ => Subtype.ext ((uniq _ j.property).trans (uniq _ k.property).symm)
  rintro ⟨j,hj⟩
  cases uniq _ hj
  simpa [Set.range_unique] using eq

variable [IsSeparated f]

omit [SmoothOfRelativeDimension 1 f] in
lemma closed_section (z : S ⟶ X) (hz : z ≫ f = 𝟙 S) :
    IsClosedImmersion z := by
  have : IsClosedImmersion (z ≫ f) := by rw [hz]; infer_instance
  exact .of_comp _ f

public theorem snc_sections (z : ι → (S ⟶ X)) (hz : ∀ i, z i ≫ f = 𝟙 S)
    (disj : Pairwise (Function.onFun Disjoint (fun i => Set.range (z i)))) :
    f.SNC (fun i => (z i).ker) := by
  have (i : ι) := closed_section f _ (hz i)
  have (i : ι) : Etale (z i ≫ f) := by rw [hz]; infer_instance
  exact snc_etale f z disj

public theorem cartier_section (z : S ⟶ X) (hz : z ≫ f = 𝟙 S) :
    z.ker.IsCartier :=
  (snc_sections f (fun _ : Unit => z) (fun _ => hz)
    (fun _ _ ne => (ne (Subsingleton.elim ..)).elim)).isCartier ()

end SNC

open Spread

variable {R : Type} [CommRing R] [IsLocalRing R]

def Positive (z : S ⟶ X) : Prop :=
  ∃ (L : X.Line) (e : X.Raw), L.Reg e ∧
    (∀ x, z.ker.stalk x = Ideal.span {e x}) ∧ L.IsAmple

lemma zeros {z : S ⟶ X} [IsClosedImmersion z] {e : X.Raw}
    (he : ∀ x, z.ker.stalk x = Ideal.span {e x}) (x : X) :
    ¬IsUnit (e x) ↔ x ∈ Set.range z := by
  have ran := z.support_ker.trans z.isClosedEmbedding.isClosed_range.closure_eq
  rw [← ran, SetLike.mem_coe, z.ker.mem_support_iff_stalk_ne_top,
    he, Ne, Ideal.span_singleton_eq_top]

lemma pos_noeth (f : X ⟶ Sp R) [IsProper f] [SmoothOfRelativeDimension 1 f]
    [ConnectedSpace (f.fiber (closedPoint R))] [IsNoetherianRing R]
    (z : Sp R ⟶ X) (hz : z ≫ f = 𝟙 _) :
    Positive z := by
  have := closed_section f z hz
  obtain ⟨L,e,hr,he⟩ := (cartier_section f z hz).exists_line
  have eq : {x | f x = closedPoint R ∧ ¬IsUnit (e x)} =
      ({z (closedPoint R)} : Set X) := by
    ext x
    rw [Set.mem_ofPred_eq, zeros he, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h,y,rfl⟩
      rw [← Hom.comp_apply, hz] at h
      exact congrArg z h
    · rintro rfl
      exact ⟨by erw [← Hom.comp_apply, hz]; rfl, Set.mem_range_self _⟩
  exact ⟨L,e,hr,he,ample_section f hr (by simp [eq]) (by simp [eq])⟩

lemma positive_local {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {f : X ⟶ Sp R} [ConnectedSpace (f.fiber (closedPoint R))]
    {z : Sp R ⟶ X} (hz : z ≫ f = 𝟙 _)
    {Y : Scheme.{0}} (g : Y ⟶ Sp A) [IsProper g] [SmoothOfRelativeDimension 1 g]
    {u : X ⟶ Y} {v : Sp R ⟶ Sp A} (sq : IsPullback u f g v)
    (w : Sp A ⟶ Y) (hw : w ≫ g = 𝟙 _) (comm : v ≫ w = z ≫ u)
    (loc : v (closedPoint R) = closedPoint A) :
    Positive z := by
  have : ConnectedSpace (g.fiber (closedPoint A)) := by
    have := isConnected_iff_connectedSpace.mpr
      ((f.fiberHomeo (closedPoint R)).connectedSpace_iff.mp inferInstance)
    have im := this.image u u.continuous.continuousOn
    erw [image_preimage_eq_of_isPullback sq.flip, Set.image_singleton, loc] at im
    exact (g.fiberHomeo _).connectedSpace_iff.mpr (isConnected_iff_connectedSpace.mp im)
  have sqw : IsPullback v z w u :=
    .of_bot (by rw [hz,hw]; exact .of_vert_isIso ⟨by simp⟩) comm sq
  have := closed_section g w hw
  have : IsAffineHom u := MorphismProperty.of_isPullback (P := @IsAffineHom)
    sq.flip inferInstance
  obtain ⟨L,e,hr,he,ha⟩ := pos_noeth g w hw
  refine ⟨_,_,hr.pull u,fun x => ?_,ha.pull_affine u⟩
  rw [← Tower.ker_comap sqw, stalk_comap, he, Ideal.map_span, Set.image_singleton]
  rfl

lemma positive_of_stage {f : X ⟶ Sp R} [ConnectedSpace (f.fiber (closedPoint R))]
    {z : Sp R ⟶ X} (hz : z ≫ f = 𝟙 _)
    [IsLocallyNoetherian S] {Y : Scheme.{0}} (g : Y ⟶ S)
    [IsProper g] [SmoothOfRelativeDimension 1 g]
    {u : X ⟶ Y} {v : Sp R ⟶ S} (sq : IsPullback u f g v)
    (w : S ⟶ Y) (hw : w ≫ g = 𝟙 _) (comm : v ≫ w = z ≫ u) :
    Positive z := by
  let j := S.fromSpecStalk (v (closedPoint R))
  let p := IsPullback.of_hasPullback g j
  let v' := Spec.map (stalkClosedPointTo v)
  have e : v' ≫ j = v := Spec_stalkClosedPointTo_fromSpecStalk v
  obtain ⟨u',h1,h2⟩ := p.exists_lift u (f ≫ v') (by rw [Category.assoc, e, sq.w])
  obtain ⟨w',w1,w2⟩ := p.exists_lift (j ≫ w) (𝟙 _) (by simp [hw])
  have sq' : IsPullback u' f (pullback.snd g j) v' :=
    .of_right (by rw [h1,e]; exact sq) h2 p
  have : SmoothOfRelativeDimension 1 (pullback.snd g j) :=
    MorphismProperty.of_isPullback p (inferInstance : SmoothOfRelativeDimension 1 g)
  refine positive_local (A := S.presheaf.stalk (v (closedPoint R))) hz
    (pullback.snd g j) sq' w' w2 ?_ Spec_closedPoint
  apply pullback.hom_ext
  · rw [Category.assoc, w1, ← Category.assoc, e, comm, Category.assoc, h1]
  · rw [Category.assoc, w2, Category.assoc, h2, ← Category.assoc, hz]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

local instance (n : ℕ) : Spreads (@SmoothOfRelativeDimension.{0} n) := by
  constructor
  intro I _ _ _ X S _ _ f cart fp hp
  obtain ⟨sm,dim⟩ := Hom.smoothOfRelativeDimension_iff_rdim.mp hp
  filter_upwards [cart.spread @Smooth fp sm, cart.spread_rdim fp (· = n) sm dim]
    with i sm dim
  exact Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨sm,dim⟩

lemma spread_mark {I : Type} [Preorder I] [OrderTop I] [Stages I]
    (T : Tower I) [T.Good] (f : X ⟶ T.obj ⊤) [IsProper f] [SmoothOfRelativeDimension 1 f]
    (z : T.obj ⊤ ⟶ X) (hz : z ≫ f = 𝟙 _) :
    ∃ i ≠ ⊤, ∃ (Y : Scheme.{0}) (g : Y ⟶ T.obj i), IsProper g ∧
      SmoothOfRelativeDimension 1 g ∧ ∃ (u : X ⟶ Y) (w : T.obj i ⟶ Y),
        IsPullback u f g (T.map le_top) ∧ w ≫ g = 𝟙 _ ∧ T.map le_top ≫ w = z ≫ u := by
  have := (Hom.smoothOfRelativeDimension_iff_rdim.mp
    (inferInstance : SmoothOfRelativeDimension 1 f)).1
  have : IsFP f := .mk
  let P : MorphismProperty Scheme.{0} := @IsProper
  let Q : MorphismProperty Scheme.{0} := @SmoothOfRelativeDimension 1
  obtain ⟨i,hi,h⟩ := (Tower.descendsWith_of_spreads (P ⊓ Q) (f := f)
    ⟨inferInstance,inferInstance⟩).family.exists_stage
  obtain ⟨Y,g,hc,hf,hg,rfl,e⟩ := h hi
  cases e
  obtain ⟨j,hj,w,h1,h2⟩ := (hc.descends (fun _ => inferInstance)
    (T.after hi).cartesian_id.natural z hz).exists_stage
  exact ⟨_,j.ne hj,_,_,(hg j).1,(hg j).2,_,w,hc le_top,h1,h2⟩

variable (f : X ⟶ Sp R) [IsProper f] [SmoothOfRelativeDimension 1 f]
  [ConnectedSpace (f.fiber (closedPoint R))]

/-- A marking on a proper smooth relative curve over any local ring,
with connected closed fiber, gives an ample line bundle. -/
public theorem marked_positive (z : Sp R ⟶ X) (hz : z ≫ f = 𝟙 _) :
    ∃ (L : X.Line) (e : X.Raw), L.Reg e ∧
      (∀ x, z.ker.stalk x = Ideal.span {e x}) ∧ L.IsAmple := by
  let T := (RingTower.fg ℤ R).spec
  obtain ⟨i,hi,Y,g,h1,h2,u,w,sq,h3,h4⟩ := @spread_mark _ _ _ _ _ T _ f
    ‹IsProper f› ‹SmoothOfRelativeDimension 1 f› z hz
  obtain ⟨i,rfl⟩ := WithTop.ne_top_iff_exists.mp hi
  have : IsLocallyNoetherian (T.obj i) := by
    change IsLocallyNoetherian (Sp (Algebra.adjoin ℤ (i : Set R)))
    have := RingTower.finiteType_fg ℤ R i
    exact isLocallyNoetherian_Spec.mpr
      (Algebra.FiniteType.isNoetherianRing ℤ (Algebra.adjoin ℤ (i : Set R)))
  exact positive_of_stage hz g sq w h3 h4

public theorem projective (z : Sp R ⟶ X) (hz : z ≫ f = 𝟙 _) :
    IsProjective f := by
  obtain ⟨_L,_,_,_,a⟩ := marked_positive f z hz
  exact a.isProjective f

public theorem affine_off_sections [Nonempty ι] (z : ι → (Sp R ⟶ X))
    (hz : ∀ i, z i ≫ f = 𝟙 _) (U : X.Opens)
    (hU : ∀ x, x ∈ U ↔ ∀ i, x ∉ Set.range (z i)) :
    IsAffineOpen U := by
  choose L e hr he ha using fun i => marked_positive f _ (hz i)
  have : X.IsSeparated := (ha Classical.ofNonempty).isSeparated
  suffices U = ⨅ i, X.unitOpen (e i) by
    rw [this]
    exact .iInf fun i => (ha i).isAffineOpen f (hr i)
  ext x
  rw [SetLike.mem_coe, hU, TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
  refine forall_congr' fun i => ?_
  have := closed_section f _ (hz i)
  rw [← zeros (he i), not_not, SetLike.mem_coe, (hr i).mem_unitOpen]

end OAI.NumberTheory.Transcendence.PeriodRelations.Proper.Curve

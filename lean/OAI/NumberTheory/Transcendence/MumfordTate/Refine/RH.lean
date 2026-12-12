module

public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.BaseChange
public import OAI.NumberTheory.Transcendence.Geo.Deligne.RH
public import OAI.NumberTheory.Transcendence.Geo.Point.Limits
import OAI.NumberTheory.Transcendence.Geo.Deligne.Excise
import OAI.NumberTheory.Transcendence.MumfordTate.Refine.Cover

/-! # Valuation-local induction for cubes

Suppose a predicate on cubes of schemes satisfies excision (for
excisive squares of cubes). We reduce proving the predicate to proving
it after base changes covering the center for the rh topology.
In particular, apply this to Cartesian cubes when singleton legs split
locally for that topology (i.e., surject on valuation points).

Below, a base change of a cube is modeled by an equifibered natural
transformation into it; by its naturality at maps to the center this
indeed means base-changing by a map to the center.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.Cube

variable {S : Scheme.{0}} {ι : Type} (P : (Cube ι ⥤ SFT S) → Prop)

structure RHLocal : Prop where
  on_empty (X) : (∀ a, IsEmpty (X.obj a).X) → P X
  excise {W X Y Z : Cube ι ⥤ SFT S} {wx : W ⟶ X} {wy : W ⟶ Y}
    {xz : X ⟶ Z} {yz : Y ⟶ Z} :
    (∀ a, IsPullback (wx.app a) (wy.app a) (xz.app a) (yz.app a)) →
    (∀ a, IsMVExcision (xz.app a).hom (yz.app a).hom) →
    P X → P Y → P W → P Z

def holdsAfter (X : Cube ι ⥤ SFT S) {U : SFT S} (f : U ⟶ X.obj empty) : Prop :=
  ∀ {Y} (τ : Y ⟶ X) (_ : NatTrans.Equifibered τ) (g : Y.obj empty ⟶ U)
    (_ : g ≫ f = τ.app empty), P Y

variable {P}

private lemma RHLocal.paste (h : RHLocal P) (X) {U L R : SFT S}
    (f : U ⟶ X.obj empty)
    (l : L ⟶ U) (r : R ⟶ U) (he : IsMVExcision l.hom r.hom)
    (hl : holdsAfter P X (l ≫ f)) (hr : holdsAfter P X (r ≫ f)) :
    holdsAfter P X f := by
  intro Y τ ht g hg
  let c := Functor.const (Cube ι) (C := SFT S)
  let G := toEmpty Y ≫ c.map g
  have Gf : G.app empty ≫ f = τ.app empty := by
    change (Y.map (𝟙 empty) ≫ g) ≫ f = _
    rw [Y.map_id, Category.id_comp, hg]
  let ll := pullback.fst (c.map l) G
  let lx := pullback.snd (c.map l) G
  let rr := pullback.fst (c.map r) G
  let rx := pullback.snd (c.map r) G
  have ls (a) : IsPullback (ll.app a) (lx.app a) l (G.app a) :=
    (IsPullback.of_hasPullback (c.map l) G).app a
  have rs (a) : IsPullback (rr.app a) (rx.app a) r (G.app a) :=
    (IsPullback.of_hasPullback (c.map r) G).app a

  have le : NatTrans.Equifibered lx :=
    equifibered_pull (xz := c.map l) (yz := G) ls (equifibered_const l)
  have re : NatTrans.Equifibered rx :=
    equifibered_pull (xz := c.map r) (yz := G) rs (equifibered_const r)
  have ss := (IsPullback.of_hasPullback lx rx).app
  refine h.excise ss
    (fun a ↦ he.baseChange (SFT.isPullback_hom (ls a)) (SFT.isPullback_hom (rs a))) ?_ ?_ ?_
  · exact hl _ (le.comp ht) (ll.app empty) (by rw [(ls _).w_assoc, Gf]; rfl)
  · exact hr _ (re.comp ht) (rr.app empty) (by rw [(rs _).w_assoc, Gf]; rfl)
  · refine hr _ ((equifibered_pull ss le).comp (re.comp ht))
      ((pullback.snd lx rx).app empty ≫ rr.app empty) ?_
    rw [Category.assoc, (rs _).w_assoc, Gf]
    rfl

/-- Base-change test for an excisive predicate. -/
lemma RHLocal.of_val [Deligne.RatioBlowup] (h : RHLocal P) (X)
    [AlgebraicGeometry.IsNoetherian (X.obj empty).X]
    (cover : ∀ {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
      {s : S.pt V} (x : (X.obj empty).pt s),
      ∃ (U : SFT S) (f : U ⟶ X.obj empty) (u : U.pt s),
        holdsAfter P X f ∧ f.pt u = x) :
    P X := by
  suffices holdsAfter P X (𝟙 _) from
    this (𝟙 X) (.of_isIso _) (𝟙 _) (Category.id_comp _)
  refine Deligne.rh_induction (P := fun {_} f ↦ holdsAfter P X f)
    ?_ ?_ (fun _ _ _ f ↦ h.paste X f) cover
  · intro U R f g hf Y τ ht k hk
    exact hf τ ht (k ≫ g) ((Category.assoc ..).trans hk)
  · intro U f he Y _ _ g _
    exact h.on_empty Y (fun a ↦
      ⟨fun x ↦ he.false ((Y.map (stop a) ≫ g).hom x)⟩)

def valSurj : MorphismProperty (SFT S) := fun _ _ f ↦
  ∀ ⦃V : Type⦄ [CommRing V] [IsDomain V] [ValuationRing V]
    ⦃s : S.pt V⦄, Function.Surjective (f.pt (s := s))

instance : (valSurj (S := S)).IsMultiplicative where
  id_mem _ := by
    intro V _ _ _ s x
    exact ⟨x,SFT.pt_id x⟩
  comp_mem f g hf hg := by
    intro V _ _ _ s x
    obtain ⟨y,rfl⟩ := hg x
    obtain ⟨z,rfl⟩ := hf y
    exact ⟨z,SFT.pt_comp ..⟩

instance : (valSurj (S := S)).IsStableUnderBaseChange where
  of_isPullback := by
    intro _ _ _ _ g f fst snd sq h V _ _ _ s x
    obtain ⟨y,e⟩ := h (g.pt x)
    have pb := SFT.isPullback_hom sq
    refine ⟨⟨pb.ptLift y.val x.val (congrArg Subtype.val e), ?_⟩, ?_⟩
    · erw [← snd.pt_over, pb.ptLift_snd]; exact x.prop
    · exact Subtype.ext (pb.ptLift_snd _ _ (congrArg Subtype.val e))

variable [Deligne.RatioBlowup]

lemma RHLocal.of_valSurj [Finite ι]
    (h : RHLocal P)
    (hs : ∀ Y, IsCartesian Y → (∀ i, IsSplitEpi (leg Y i)) → P Y)
    (X : Cube ι ⥤ SFT S) [AlgebraicGeometry.IsNoetherian (X.obj empty).X]
    (hx : IsCartesian X)
    (hc : ∀ i, valSurj (leg X i)) : P X := by
  let := Fintype.ofFinite ι
  let a : Cube ι := Opposite.op Finset.univ
  have hv : valSurj (X.map (stop a)) :=
    IsCartesian.property valSurj hx (stop a) (fun i _ _ ↦ hc i)
  refine h.of_val X ?_
  intro V _ _ _ s x
  obtain ⟨u,e⟩ := hv x
  refine ⟨_,_,u,?_,e⟩
  intro Y τ ht g hg
  refine hs Y (IsCartesian.of_equifibered hx ht) (fun i ↦ ?_)
  have hi : i ∈ a.unop := Finset.mem_univ _
  refine split_pull (ht (stop (one i))) (g ≫ X.map (tooth hi)) ?_
  rw [Category.assoc, ← X.map_comp]
  exact hg

omit [Deligne.RatioBlowup] in
lemma closed_lift {V : Type} [CommRing V] [IsDomain V] {s : S.pt V}
    {X Y : SFT S} (f : X ⟶ Y) [IsClosedImmersion f.hom] (y : Y.pt s)
    (hy : y.val.hom (genericPoint (Sp V)) ∈ Set.range f.hom) :
    y ∈ Set.range f.pt := by
  have : Surjective (pullback.fst y.val.hom f.hom) := by
    constructor
    intro z
    apply (genericPoint_specializes z).mem_closed
      (pullback.fst y.val.hom f.hom).isClosedEmbedding.isClosed_range
    rwa [Scheme.Pullback.range_fst]
  have := isIso_of_isClosedImmersion_of_surjective (pullback.fst y.val.hom f.hom)
  let x : X.X.pt V := ⟨inv (pullback.fst y.val.hom f.hom) ≫ pullback.snd _ _⟩
  have e : f.hom.pt x = y.val := by
    apply Scheme.pt.ext
    rw [Scheme.pt.hom_pt]
    dsimp [x]
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
  exact ⟨⟨x, by rw [← f.pt_over, e, y.prop]⟩, Subtype.ext e⟩

lemma RHLocal.of_closedCover
    (h : RHLocal P)
    (hs : ∀ Y, IsCartesian Y → (∃ i, IsIso (leg Y i)) → P Y)
    (X : Cube ι ⥤ SFT S) [AlgebraicGeometry.IsNoetherian (X.obj empty).X]
    (hx : IsCartesian X)
    (hc : ∀ i, IsClosedImmersion (leg X i).hom)
    (hu : ∀ x, ∃ i, x ∈ Set.range (leg X i).hom) :
    P X := by
  refine h.of_val X ?_
  intro V _ _ _ s x
  obtain ⟨i,hi⟩ := hu (x.val.hom (genericPoint (Sp V)))
  obtain ⟨u,e⟩ := closed_lift (leg X i) x hi
  refine ⟨_,_,u,?_,e⟩
  intro Y τ ht g hg
  refine hs Y (IsCartesian.of_equifibered hx ht) ⟨i,?_⟩
  have : Mono (leg X i) := SFT.mono_of_hom _
  have sq := ht (stop (one i))
  have : Mono (leg Y i) := sq.mono_fst_of_mono this
  have : IsSplitEpi (leg Y i) := split_pull sq g hg
  exact isIso_of_mono_of_isSplitEpi _

end OAI.NumberTheory.Transcendence.Cube

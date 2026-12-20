module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Test.EtaleNeighborhood
public import OAI.NumberTheory.Transcendence.Geo.Limit.Base
import OAI.NumberTheory.Transcendence.Geo.Limit.Rings
import Mathlib.CategoryTheory.Presentable.Directed
import Mathlib.CategoryTheory.Filtered.Final

/-!
# Henselization along p

Scheme flavor for affines. As for strict localization in
the Deep.Et project, we specify directly a directed
neighborhood tower compatible with the continuity framework.
Here the base category is that of étale neighborhoods along p.

`S := system p X` gives a `System p X`, a directed tower
of neighborhoods (`S.proj i` over X, neighborhood
when `i ≠ ⊤`). `Hen p X` is the top object. On users needing
finite stages: `S.tower` is an instance of `Spread.Tower` with
apex `⊤`, good (limit and qcqs/aff finiteness).
Start at any stage `i ≠ ⊤` (see `Spread.exists_stage`);
given any further affine neighborhood, a transition factors it
(`S.lift`). We also provide APIs for lifting maps.

Henselian property, pointwise universal property, compatibility with
finite base-change are proved separately.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes
open CategoryTheory Limits Opposite AlgebraicGeometry Spread

variable (p : ℕ) (X : Scheme.{0})

/-- A directed tower of étale neighborhoods, with projections and
a lifting property. -/
public structure System where
  I : Type
  [pre : Preorder I]
  [top : OrderTop I]
  [stages : Stages I]
  tower : Tower I
  [good : tower.Good]
  affine (i : I) : IsAffine (tower.obj i)
  proj (i : I) : tower.obj i ⟶ X
  compat {i j : I} (h : i ≤ j) : tower.map h ≫ proj i = proj j
  nhd {i : I} (hi : i ≠ ⊤) : IsNeighborhood p (proj i)
  lift {i : I} (hi : i ≠ ⊤) {Y : Scheme.{0}} [IsAffine Y] {f : Y ⟶ tower.obj i}
      (hn : IsNeighborhood p f) :
      ∃ j ≠ ⊤, ∃ hij : i ≤ j, ∃ s, s ≫ f = tower.map hij

/-- A map out of the image can be continued to a map *in* the image. -/
lemma extend_final {D : Type*} [Category* D] {I : Type} [Preorder I] [IsDirectedOrder I]
    (F : I ⥤ D) [F.Final] {i : I} {d : D} (s : F.obj i ⟶ d) :
    ∃ j, ∃ h : i ≤ j, ∃ t, s ≫ t = F.map (homOfLE h) := by
  let k := Functor.Final.lift F d
  let t : d ⟶ F.obj k := Functor.Final.homToLift F d
  obtain ⟨m, h, l⟩ := exists_ge_ge i k
  obtain ⟨n, u, e⟩ := Functor.Final.exists_coeq F (s ≫ t ≫ F.map (homOfLE l)) (F.map (homOfLE h))
  refine ⟨n, h.trans (leOfHom u), t ≫ F.map (homOfLE l) ≫ F.map u, ?_⟩
  rw [← Category.assoc t, ← Category.assoc, e, ← F.map_comp]
  congr 1

namespace Build
open MorphismProperty

abbrev CatN := (IsNeighborhood.property p).CostructuredArrow ⊤ Scheme.Spec X

variable {p X} {A B : CatN p X}

abbrev src (A : CatN p X) : Scheme.{0} := Spec A.left.unop
abbrev pr (A : CatN p X) : src A ⟶ X := A.hom
lemma nhd (A : CatN p X) : IsNeighborhood p (pr A) := A.prop

abbrev arr (u : A ⟶ B) : src A ⟶ src B := Scheme.Spec.map u.left
lemma over (u : A ⟶ B) : arr u ≫ (pr B) = (pr A) := u.w

lemma arr_comp {E : CatN p X} (u : A ⟶ B) (v : B ⟶ E) :
    arr (u ≫ v) = arr u ≫ arr v := Scheme.Spec.map_comp ..

lemma arr_injective : Function.Injective (arr (A := A) (B := B)) := by
  intro u v e
  ext : 1
  exact Scheme.Spec.map_injective e

lemma arr_full (f : src A ⟶ src B) (w : f ≫ (pr B) = (pr A)) :
    ∃ u : A ⟶ B, arr u = f := by
  obtain ⟨g, rfl⟩ := Scheme.Spec.map_surjective f
  exact ⟨MorphismProperty.CostructuredArrow.homMk g trivial w, rfl⟩

lemma object {Y : Scheme.{0}} [IsAffine Y] {f : Y ⟶ X} (h : IsNeighborhood p f) :
    ∃ A : CatN p X, ∃ s, s ≫ f = (pr A) :=
  ⟨MorphismProperty.CostructuredArrow.mk ⊤ (Y.isoSpec.inv ≫ f)
    ((IsNeighborhood.of_isIso _ _).comp h), _, rfl⟩

lemma exists_small (p : ℕ) (X : Scheme.{0}) :
    EssentiallySmall.{0} (CatN p X) := by
  apply essentiallySmall_costructuredArrow_Spec
  intro _ _ _ h
  have := (show IsNeighborhood _ _ from h).etale
  infer_instance

lemma pull_aff {Y Z : Scheme.{0}} [IsAffine X] [IsAffine Y] [IsAffine Z]
    (f : Y ⟶ X) (g : Z ⟶ X) : IsAffine (pullback f g) :=
  isAffine_of_isAffineHom (pullback.fst f g)

lemma eq_next {Y Z : Scheme.{0}} [IsAffine X] [IsAffine Y] [IsAffine Z]
    {f : Z ⟶ X} (hf : IsNeighborhood p f)
    (u v : Y ⟶ Z) (w : u ≫ f = v ≫ f) :
    ∃ (V : Scheme.{0}) (j : V ⟶ Y), IsAffine V ∧ IsNeighborhood p j ∧ j ≫ u = j ≫ v := by
  have d : IsNeighborhood p (pullback.diagonal f) :=
    .of_comp (g := pullback.snd f f) (by simp; exact .of_isIso ..)
      (hf.pullback (.of_hasPullback ..))
  have := pull_aff f f
  let l := pullback.lift u v w
  refine ⟨_, pullback.snd (pullback.diagonal f) l, pull_aff ..,
    d.pullback (.of_hasPullback ..), ?_⟩
  rw [show u = l ≫ pullback.fst f f from (pullback.lift_fst ..).symm,
      show v = l ≫ pullback.snd f f from (pullback.lift_snd ..).symm]
  simp [← pullback.condition_assoc]

lemma refine_source (A : CatN p X) {Y : Scheme.{0}} [IsAffine Y]
    {f : Y ⟶ src A} (hf : IsNeighborhood p f) :
    ∃ E, ∃ u : E ⟶ A, ∃ s, s ≫ f = arr u := by
  obtain ⟨E, s, e⟩ := object (hf.comp (nhd A))
  obtain ⟨u, hu⟩ := arr_full (A := E) (B := A) (s ≫ f) ((Category.assoc ..).trans e)
  exact ⟨E, u, s, hu.symm⟩

lemma cofil (p : ℕ) (X : Scheme.{0}) [IsAffine X] : IsCofiltered (CatN p X) where
  nonempty := let ⟨A, _⟩ := object (IsNeighborhood.of_isIso p (𝟙 X)); ⟨A⟩
  cone_objs A B := by
    have := pull_aff (pr A) (pr B)
    obtain ⟨E, v, s, e⟩ := refine_source B ((nhd A).pullback (.of_hasPullback _ (pr B)))
    obtain ⟨u, _⟩ := arr_full (A := E) (B := A) (s ≫ pullback.fst ..) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, e, over])
    exact ⟨E, u, v, trivial⟩
  cone_maps A B u v := by
    obtain ⟨Y, f, _, hf, w⟩ := eq_next (nhd B) (arr u) (arr v) (by rw [over, over])
    obtain ⟨E, t, s, e⟩ := refine_source A hf
    exact ⟨E, t, arr_injective (by rw [arr_comp, arr_comp, ← e, Category.assoc, w, Category.assoc])⟩

abbrev ringF : (CatN p X)ᵒᵖ ⥤ CommRingCat.{0} where
  obj a := a.unop.left.unop
  map u := u.unop.left.unop
  map_id _ := rfl
  map_comp _ _ := rfl

section

attribute [local implicit_reducible] WithTop.recTopCoe

variable {I : Type} [Preorder I] (F : I ⥤ CommRingCat.{0})

abbrev ringStage : RingTower I where
  obj := F.obj
  map h := F.map (homOfLE h)
  map_refl i := F.map_id i
  map_comp _ _ := (F.map_comp ..).symm

@[implicit_reducible]
def limRing : RingTower (WithTop I) :=
  (ringStage F).withTop (colimit.ι F) (fun _ _ _ => colimit.w F _)

instance [IsDirectedOrder I] [Nonempty I] : (limRing F).Good := by
  have hc := isColimitOfPreserves (forget _) (colimit.isColimit F)
  exact RingTower.good_withTop _ _ _
    (Types.jointly_surjective_of_isColimit hc)
    (fun i x y h => by
      obtain ⟨j, t, e⟩ := (Types.FilteredColimit.isColimit_eq_iff' hc (i := i) x y).mp h
      exact ⟨j, leOfHom t, e⟩)

end

attribute [local implicit_reducible] WithTop.recTopCoe

variable {I : Type} [Preorder I] (F : I ⥤ (CatN p X)ᵒᵖ)

abbrev tower := (limRing (F ⋙ ringF)).spec

abbrev st (i : I) : (tower F).obj (↑i) ⟶ X := pr (F.obj i).unop

lemma stage {i j : I} (h : (↑i : WithTop I) ≤ ↑j) :
    (tower F).map h ≫ st F i = st F j :=
  over (F.map (homOfLE (WithTop.coe_le_coe.mp h))).unop

variable [IsDirectedOrder I] [Nonempty I]

omit [Nonempty I] in
lemma stage_agree (i j : I) :
    (tower F).map le_top ≫ st F i = (tower F).map le_top ≫ st F j := by
  have via {i k : I} (h : i ≤ k) :
      (tower F).map le_top ≫ st F i = (tower F).map le_top ≫ st F k := by
    rw [← stage F (WithTop.coe_le_coe.mpr h), Tower.map_comp_assoc]
  obtain ⟨k, h, h'⟩ := exists_ge_ge i j
  exact (via h).trans (via h').symm

def build [F.Final] : System p X where
  I := WithTop I
  tower := tower F
  affine _ := inferInstance
  proj := WithTop.recTopCoe ((tower F).map le_top ≫ st F Classical.ofNonempty) (st F)
  compat {i j} h := by
    cases i using WithTop.recTopCoe with
    | top =>
        cases j using WithTop.recTopCoe with
        | coe j => exact (WithTop.not_top_le_coe _ h).elim
        | top =>
          rw [Tower.map_refl, Category.id_comp]
    | coe i =>
        cases j using WithTop.recTopCoe with
        | top => exact stage_agree ..
        | coe j => exact stage ..
  nhd {i} hi := by
    obtain ⟨k, rfl⟩ := WithTop.ne_top_iff_exists.mp hi
    exact nhd (F.obj k).unop
  lift {i} hi Y _ f hf := by
    obtain ⟨k, rfl⟩ := WithTop.ne_top_iff_exists.mp hi
    obtain ⟨E, u, s, e⟩ := refine_source (F.obj k).unop hf
    obtain ⟨j, l, t, w⟩ := extend_final F u.op
    have h : t.unop ≫ u = (F.map (homOfLE l)).unop :=
      congrArg Quiver.Hom.unop w
    refine ⟨↑j, WithTop.coe_ne_top, WithTop.coe_le_coe.mpr l, arr t.unop ≫ s, ?_⟩
    exact (Category.assoc ..).trans ((congrArg (arr t.unop ≫ ·) e).trans
      (((arr_comp t.unop u).symm.trans (congrArg arr h))))

lemma exists_system (p : ℕ) (X : Scheme.{0}) [IsAffine X] :
    Nonempty (System p X) := by
  have := exists_small p X
  have := cofil p X
  let e := equivSmallModel.{0} (CatN p X)
  have := IsCofiltered.of_equivalence e
  obtain ⟨I, _, _, _, F, _⟩ := IsFiltered.exists_directed (SmallModel.{0} (CatN p X))ᵒᵖ
  exact ⟨build (F ⋙ e.inverse.op)⟩

end Build

public section
attribute [instance] System.pre System.top System.stages System.good System.affine
attribute [reassoc] System.compat

/-- Chosen neighborhood tower. -/
def system [IsAffine X] : System p X :=
  Classical.choice (Build.exists_system p X)

@[expose] section

namespace System
variable {p X} (S : System p X)
variable {Y Z : Scheme.{0}} [IsAffine Y] [IsAffine Z] {f : Y ⟶ Z} {i : S.I}

lemma lift_over (hi : i ≠ ⊤) (g : S.tower.obj i ⟶ Z)
    (h : IsNeighborhood p f) :
    ∃ j ≠ ⊤, ∃ hij : i ≤ j, ∃ u, u ≫ f = S.tower.map hij ≫ g := by
  have := Build.pull_aff f g
  obtain ⟨j, hj, hij, s, w⟩ := S.lift hi (h.pullback (.of_hasPullback _ g))
  exact ⟨j, hj, hij, s ≫ pullback.fst .., by
    rw [Category.assoc, pullback.condition, ← Category.assoc, w]⟩

lemma unique_over (hi : i ≠ ⊤) (g : S.tower.obj i ⟶ Z) (h : IsNeighborhood p f) :
    ∃! u, u ≫ f = S.tower.map le_top ≫ g := by
  obtain ⟨j, hj, hij, u, hu⟩ := S.lift_over hi g h
  refine ⟨S.tower.map le_top ≫ u, by simp [hu], ?_⟩
  intro v hv
  change v ≫ f = S.tower.map le_top ≫ g at hv
  have := h.etale
  obtain ⟨k, hk, hjk, w, rfl, e⟩ := (S.tower.descends_map hj f (u ≫ f) v
    (by rw [hv, hu, Tower.map_comp_assoc])).exists_stage
  obtain ⟨U, t, _, ht, he⟩ := Build.eq_next h w (S.tower.map hjk ≫ u) (by
    rw [e, Category.assoc])
  obtain ⟨l, _, hkl, s, hs⟩ := S.lift hk ht
  rw [← S.tower.map_comp hkl le_top, Category.assoc, ← hs, Category.assoc s, he,
    ← Category.assoc s, hs, Tower.map_comp_assoc, Tower.map_comp_assoc]

lemma unique_lift (g : X ⟶ Z) (h : IsNeighborhood p f) :
    ∃! u, u ≫ f = S.proj ⊤ ≫ g := by
  obtain ⟨k, hk⟩ := exists_stage S.I
  simpa only [S.compat_assoc] using S.unique_over hk (S.proj k ≫ g) h

end System

/-- Henselization of an affine scheme along p. -/
@[implicit_reducible] def Hen [IsAffine X] : Scheme.{0} := (system p X).tower.obj ⊤

namespace Hen

variable [IsAffine X]

instance : IsAffine (Hen p X) := (system p X).affine ⊤

@[implicit_reducible] def π : Hen p X ⟶ X := (system p X).proj ⊤

/-- If a map to X factors uniquely through every affine neighborhood,
it factors uniquely through Hen. -/
lemma unique (Y : Scheme.{0}) (f : Y ⟶ X)
    (h : ∀ (W : Scheme.{0}) [IsAffine W] (n : W ⟶ X), IsNeighborhood p n →
      ∃! u, u ≫ n = f) :
    ∃! g, g ≫ π p X = f := by
  let S := system p X
  choose u um using fun i : Stage S.I => h _ _ (S.nhd i.2)
  have w (i) : u i ≫ S.proj i = f := (um i).1
  have eq (i : Stage S.I) {v} (e : v ≫ S.proj i = f) : v = u i := (um i).2 v e
  obtain ⟨g, hg⟩ := S.tower.limiting.exists_lift u (by
    intro i j hij
    apply eq
    rw [Category.assoc, S.compat, w])
  change ∃! g, g ≫ S.proj ⊤ = f
  refine ⟨g, ?_, ?_⟩
  · let i : Stage S.I := Classical.ofNonempty
    change g ≫ S.proj ⊤ = f
    rw [← S.compat (i := i.val) le_top, ← Category.assoc, hg i, w]
  · intro y hy
    apply S.tower.limiting.hom_ext
    intro i
    rw [hg i]
    apply eq
    rw [Category.assoc, S.compat]
    exact hy

variable {X} {Y Z : Scheme.{0}} [IsAffine Y] [IsAffine Z]

lemma unique_map (f : X ⟶ Y) : ∃! g, g ≫ π p Y = π p X ≫ f :=
  unique p Y _ _ (fun _ _ _ h => (system p X).unique_lift f h)

/-- Henselization is functorial. -/
def map (f : X ⟶ Y) : Hen p X ⟶ Hen p Y := (unique_map p f).choose

@[reassoc]
lemma naturality (f : X ⟶ Y) : map p f ≫ π p Y = π p X ≫ f :=
  (unique_map p f).choose_spec.left

lemma eq (f : X ⟶ Y) {g} (h : g ≫ π p Y = π p X ≫ f) : g = map p f :=
  (unique_map p f).choose_spec.right g h

@[simp] lemma map_id : map p (𝟙 X) = 𝟙 _ := (eq p _ (by simp)).symm

lemma map_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    map p (f ≫ g) = map p f ≫ map p g :=
  (eq p _ (by rw [Category.assoc, naturality, naturality_assoc])).symm

variable {p} {n : Y ⟶ X}

lemma uniq_over (f : Z ⟶ X) (hn : IsNeighborhood p n) :
    ∃! g, g ≫ n = π p Z ≫ f :=
  (system p Z).unique_lift f hn

lemma iso_of_nhd (hn : IsNeighborhood p n) : IsIso (map p n) := by
  have lift {W : Scheme.{0}} [IsAffine W] {m : W ⟶ X} (h : IsNeighborhood p m) :
      ∃! g, g ≫ m = π p X := by
    simpa only [Category.comp_id] using uniq_over (𝟙 _) h
  obtain ⟨v, hv⟩ := (lift hn).exists
  obtain ⟨w, hw⟩ := (unique p Y _ v (by
    intro W _ m h
    have e (g) : g ≫ m = v ↔ g ≫ m ≫ n = π p X := by
      rw [← Category.assoc]
      exact ⟨fun l => by rw [l, hv], fun l => (lift hn).unique l hv⟩
    simpa only [e] using lift (h.comp hn))).exists
  refine ⟨w, ?_, ?_⟩
  · rw [← map_id]
    apply eq
    rw [Category.assoc, hw, Category.comp_id]
    apply (uniq_over n hn).unique _ rfl
    rw [Category.assoc, hv, naturality]
  · rw [← map_id]
    apply eq
    rw [Category.assoc, naturality, ← Category.assoc, hw, hv, Category.comp_id]

omit [IsAffine X] [IsAffine Y] in
lemma pt_uniq {A : Type} [CommRing A] (x : X.pt A) (m : Y ⟶ X) :
    (∃! y, m.pt y = x) ↔ ∃! g, g ≫ m = x.hom := by
  constructor
  · rintro ⟨y, e, u⟩
    exact ⟨y.hom, congrArg Scheme.pt.hom e,
      fun g h => congrArg Scheme.pt.hom (u ⟨g⟩ (Scheme.pt.ext h))⟩
  · rintro ⟨g, e, u⟩
    exact ⟨⟨g⟩, Scheme.pt.ext e, fun y h => Scheme.pt.ext (u _ (congrArg Scheme.pt.hom h))⟩

/-- Henselization does not change the fiber on which p is nilpotent. -/
lemma pt (p : ℕ) (X : Scheme.{0}) [IsAffine X] {A : Type} [CommRing A]
    (h : IsNilpotent (p : A)) :
    Function.Bijective ((π p X).pt : (Hen p X).pt A → _) := by
  rw [Function.bijective_iff_existsUnique]
  intro x
  exact (pt_uniq x _).mpr (unique p X _ _ (fun _ _ n hn => (pt_uniq x _).mp
    ((Function.bijective_iff_existsUnique _).mp (hn.pt_bijective h) x)))

end Hen
end
end
end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes

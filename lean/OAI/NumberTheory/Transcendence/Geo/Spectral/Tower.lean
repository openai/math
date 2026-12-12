module

public import OAI.NumberTheory.Transcendence.Geo.Spectral.Basic
public import OAI.NumberTheory.Transcendence.Geo.TopSite.Basic
public import OAI.NumberTheory.Transcendence.Geo.Topos.SiteTower

/-!
# Towers of topological spaces

Convenient bundling for inverse systems over a directed preorder; parallel to `SiteTower`.
In this file we concentrate on inverse limits of spectral spaces along spectral maps.
Offers the pointwise criterion (compatible points lift, specializations jointly detected)
and results including finite detection of patch emptiness.
Also prove that for spectral limits the tower of sites is coherent.
-/

@[expose] public section
noncomputable section

open Set Filter Topology TopologicalSpace

namespace OAI.NumberTheory.Transcendence
open Spectral

universe u v w

structure TopTower (I : Type w) [Preorder I] where
  obj : I → Type u
  tip : Type v
  [topObj : ∀ i, TopologicalSpace (obj i)]
  [topTip : TopologicalSpace tip]
  step {i j : I} (h : i ≤ j) : C(obj j, obj i)
  proj (i : I) : C(tip, obj i)
  step_refl (i : I) : step (le_refl i) = ContinuousMap.id _
  step_trans {i j k : I} (h : i ≤ j) (h' : j ≤ k) :
    step (h.trans h') = (step h).comp (step h')
  step_proj {i j : I} (h : i ≤ j) : (step h).comp (proj j) = proj i

namespace TopTower

attribute [instance] topObj topTip

variable {I : Type*} [Preorder I] (T : TopTower I) {i j k : I}

@[simp] lemma step_step (h : i ≤ j) (g : j ≤ k) (x : T.obj k) :
    T.step h (T.step g x) = T.step (h.trans g) x := by
  rw [T.step_trans h g]
  rfl

@[simp] lemma step_proj_apply (h : i ≤ j) (x : T.tip) :
    T.step h (T.proj j x) = T.proj i x := by
  exact DFunLike.congr_fun (T.step_proj h) x

/-- Criterion to be a spectral tower with its inverse limit. Gives
the usual universal property (even among all topological spaces). -/
structure IsSpectralLimit : Prop where
  obj : ∀ i, SpectralSpace (T.obj i)
  tip : SpectralSpace T.tip
  step {i j : I} (h : i ≤ j) : IsSpectralMap (T.step h)
  proj (i : I) : IsSpectralMap (T.proj i)
  points (x : ∀ i, T.obj i)
      (hx : ∀ ⦃i j⦄ (h : i ≤ j), T.step h (x j) = x i) :
    ∃ y, ∀ i, T.proj i y = x i
  detect {x y : T.tip} : (∀ i, T.proj i x ⤳ T.proj i y) → x ⤳ y

def base : Set (Set T.tip) :=
  {U | ∃ i, ∃ s : Set (T.obj i), IsOpen s ∧ IsCompact s ∧ T.proj i ⁻¹' s = U}

namespace IsSpectralLimit

variable {T} (L : T.IsSpectralLimit)
include L

lemma ext {x y : T.tip} (h : ∀ i, T.proj i x = T.proj i y) : x = y := by
  have := L.tip
  apply Inseparable.eq
  apply Specializes.antisymm <;> apply L.detect <;> intro i <;> rw [h]

lemma subbasis : T.topTip = generateFrom T.base := by
  have := L.tip
  apply subbasis_of_specializes
  · rintro _ ⟨i, s, ho, hc, rfl⟩
    exact ⟨ho.preimage (T.proj i).continuous, (L.proj i).isCompact_preimage_of_isOpen ho hc⟩
  · intro x y h
    refine L.detect fun i => ?_
    have := L.obj i
    exact (specializes_iff_subbasis PrespectralSpace.isTopologicalBasis.eq_generateFrom).mpr
      fun s ⟨ho, hc⟩ => h _ ⟨i, s, ho, hc, rfl⟩

section
variable {X : Type*} [TopologicalSpace X]

lemma continuous_iff {f : X → T.tip} : Continuous f ↔ ∀ i, Continuous (T.proj i ∘ f) := by
  constructor
  · exact fun h i => (T.proj i).continuous.comp h
  intro h
  rw [L.subbasis, continuous_generateFrom_iff]
  rintro _ ⟨i, s, ho, -, rfl⟩
  exact ho.preimage (h i)

lemma spectral_iff [CompactSpace X] [QuasiSeparatedSpace X] {f : X → T.tip} :
    IsSpectralMap f ↔ ∀ i, IsSpectralMap (T.proj i ∘ f) := by
  constructor
  · exact fun h i => (L.proj i).comp h
  intro h
  apply isSpectralMap_of_subbasis L.subbasis
  rintro _ ⟨i, s, ho, hc, rfl⟩
  exact ⟨ho.preimage (h i).continuous, (h i).isCompact_preimage_of_isOpen ho hc⟩

lemma lift (f : ∀ i, C(X, T.obj i)) (hf : ∀ ⦃i j⦄ (h : i ≤ j), (T.step h).comp (f j) = f i) :
    ∃! g : C(X, T.tip), ∀ i, (T.proj i).comp g = f i := by
  choose g hg using fun x => L.points (fun i => f i x)
    (fun _ _ h => DFunLike.congr_fun (hf h) x)
  have : Continuous g := L.continuous_iff.mpr fun i => by
    rw [show T.proj i ∘ g = f i from funext (fun x => hg x i)]
    exact (f i).continuous
  exact ⟨⟨g, this⟩, fun i => ContinuousMap.ext (fun x => hg x i),
    fun _ h => ContinuousMap.ext fun x =>
      L.ext fun i => (DFunLike.congr_fun (h i) x).trans (hg x i).symm⟩

end

variable [IsDirectedOrder I]

lemma sync {U V : Set T.tip} (hu : U ∈ T.base) (hv : V ∈ T.base) :
    ∃ i, (∃ s, IsOpen s ∧ IsCompact s ∧ T.proj i ⁻¹' s = U) ∧
      ∃ t, IsOpen t ∧ IsCompact t ∧ T.proj i ⁻¹' t = V := by
  obtain ⟨i, s, ho, hc, rfl⟩ := hu
  obtain ⟨j, t, ho', hc', rfl⟩ := hv
  obtain ⟨k, h, h'⟩ := exists_ge_ge i j
  exact ⟨k, ⟨_, ho.preimage (T.step h).continuous,
    (L.step h).isCompact_preimage_of_isOpen ho hc, by ext; simp⟩,
    _, ho'.preimage (T.step h').continuous, (L.step h').isCompact_preimage_of_isOpen ho' hc',
    by ext; simp⟩

lemma basis [Nonempty I] : IsTopologicalBasis T.base := by
  apply isTopologicalBasis_of_subbasis_of_finiteInter L.subbasis
  constructor
  · let i : I := Classical.ofNonempty
    have := L.obj i
    exact ⟨i, _, isOpen_univ, isCompact_univ, rfl⟩
  · intro U hu V hv
    obtain ⟨i, ⟨s, ho, hc, rfl⟩, t, ho', hc', rfl⟩ := L.sync hu hv
    have := L.obj i
    exact ⟨i, _, ho.inter ho', QuasiSeparatedSpace.inter_isCompact s t ho hc ho' hc', rfl⟩

lemma mem_base [Nonempty I] {U : Set T.tip} (ho : IsOpen U) (hc : IsCompact U) : U ∈ T.base := by
  obtain ⟨s, hs, rfl⟩ := eq_finite_iUnion_of_isTopologicalBasis_of_isCompact_open
    (Subtype.val : T.base → Set T.tip) (by simpa using L.basis) U hc ho
  clear ho hc
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    simp
    exact ⟨Classical.ofNonempty, _, isOpen_empty, isCompact_empty, rfl⟩
  | @insert a s _ _ ih =>
    obtain ⟨i, ⟨t, ho, hc, e⟩, u, ho', hc', e'⟩ := L.sync a.2 ih
    rw [biUnion_insert, ← e, ← e']
    exact ⟨i, _, ho.union ho', hc.union hc', rfl⟩

lemma refine {x : T.tip} {u : Set (T.obj i)} {W : Set T.tip}
    (hu : u ∈ 𝓝 (T.proj i x)) (hW : W ∈ 𝓝 x) :
    ∃ j, ∃ h : i ≤ j, ∃ v : Set (T.obj j),
      IsOpen v ∧ IsCompact v ∧ T.proj j x ∈ v ∧ v ⊆ T.step h ⁻¹' u ∧ T.proj j ⁻¹' v ⊆ W := by
  have : Nonempty I := ⟨i⟩
  obtain ⟨_, ⟨k, w, ho, -, rfl⟩, hx, hsub⟩ := L.basis.mem_nhds_iff.mp hW
  obtain ⟨j, h, h'⟩ := exists_ge_ge i k
  have hn : (T.step h ⁻¹' u ∩ T.step h' ⁻¹' w) ∈ 𝓝 (T.proj j x) :=
    inter_mem ((T.step h).continuous.tendsto _ (by rwa [T.step_proj_apply]))
      ((T.step h').continuous.tendsto _ (by rw [T.step_proj_apply]; exact ho.mem_nhds hx))
  have := L.obj j
  obtain ⟨v, ⟨hvo, hvc⟩, hxv, hv⟩ := PrespectralSpace.isTopologicalBasis.mem_nhds_iff.mp hn
  refine ⟨j, h, v, hvo, hvc, hxv, hv.trans inter_subset_left, fun y hy => hsub ?_⟩
  simpa using (hv hy).2

/-- If a patch-closed condition at each stage, strengthening along the tower,
has no solutions in the limit, it is already unsatisfiable at some stage. -/
theorem detect_empty {b : I} (A : ∀ j, i ≤ j → Set (T.obj j))
    (hp : ∀ j h, IsPatchClosed (A j h))
    (hm : ∀ ⦃j k⦄ (h : i ≤ j) (e : j ≤ k), MapsTo (T.step e) (A k (h.trans e)) (A j h))
    (hempty : ∀ x, ¬ ∀ j h, T.proj j x ∈ A j h) (hb : i ≤ b) :
    ∃ j, ∃ e : b ≤ j, A j (hb.trans e) = ∅ := by
  classical
  have : Nonempty I := ⟨i⟩
  by_contra! H
  -- choose eventual points
  choose k hb' hk using fun j => exists_ge_ge b j
  choose y hy using fun j => H (k j) (hb' j)
  let f (j l : I) : T.obj j :=
    if h : j ≤ k l then T.step h (y l) else T.step (hk j) (y j)
  let u := Ultrafilter.of (atTop : Filter I)
  have eventually (j : I) : ∀ᶠ l in (u : Filter I), j ≤ k l :=
    Ultrafilter.of_le _ ((eventually_ge_atTop j).mono fun l h => h.trans (hk l))
  have := L.obj
  let x (j : I) := Spectral.lim (u.map (f j))
  have hx {j m} (h : j ≤ m) : T.step h (x m) = x j := by
    dsimp only [x]
    rw [← Spectral.lim_map (L.step h), Ultrafilter.map_map]
    refine congrArg Spectral.lim (Ultrafilter.coe_inj.mp (Filter.map_congr ?_))
    exact (eventually m).mono (fun l hl => by simp [f, hl, h.trans hl])
  obtain ⟨z, hz⟩ := L.points x @hx
  refine hempty z fun j h => ?_
  rw [hz]
  refine isPatchClosed_iff_lim.mp (hp _ _) _ ?_
  change ∀ᶠ l in (u : Filter I), f j l ∈ _
  exact (eventually j).mono fun l hl => by simpa [f, hl] using hm h hl (hy l)

theorem detect_patch_empty {A : Set (T.obj i)} (hp : IsPatchClosed A)
    (hempty : T.proj i ⁻¹' A = ∅) :
    ∃ j, ∃ h : i ≤ j, T.step h ⁻¹' A = ∅ := by
  refine L.detect_empty (fun j h => T.step h ⁻¹' A) (fun j h => hp.preimage (L.step h))
    ?_ ?_ le_rfl
  · intro j k h e x hx; simpa using hx
  · intro x hx
    have : x ∈ T.proj i ⁻¹' A := by simpa using hx i le_rfl
    simp [hempty] at this

end IsSpectralLimit

/-! ## Intersections in a fixed spectral space -/

section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable (s : I → Set X) (hs : Antitone s) (f : C(Y, X)) (hf : ∀ i y, f y ∈ s i)

/-- The tower of a decreasing family of subspaces, with cone `Y`. -/
abbrev subspaceTower : TopTower I where
  obj i := s i
  tip := Y
  step h := ⟨inclusion (hs h), continuous_inclusion _⟩
  proj i := ⟨fun y => ⟨_, hf i y⟩, f.continuous.subtype_mk _⟩
  step_refl _ := rfl
  step_trans _ _ := rfl
  step_proj _ := rfl

theorem subspaceTower_limit [Nonempty I] [IsDirectedOrder I] [SpectralSpace X]
    (hp : ∀ i, IsPatchClosed (s i)) (he : IsEmbedding f)
    (hr : ∀ x, (∀ i, x ∈ s i) → x ∈ range f) :
    (subspaceTower s hs f hf).IsSpectralLimit := by
  let i₀ : I := Classical.ofNonempty
  have hc : IsPatchClosed (range f) := by
    rw [show range f = ⋂ i, s i from le_antisymm
      (by rintro _ ⟨y, rfl⟩; exact mem_iInter.mpr (fun i => hf i y))
      (fun x hx => hr x (mem_iInter.mp hx))]
    exact isPatchClosed_iInter hp
  refine {
    obj i := (hp i).spectralSpace
    tip := spectralSpace_of_isEmbedding he hc
    step {i j} _ := isSpectralMap_of_comp .subtypeVal (hp j).isSpectralMap
    proj i := isSpectralMap_of_comp .subtypeVal
      (isSpectralMap_of_isInducing he.isInducing hc)
    points := ?_
    detect := fun h => he.isInducing.specializes_iff.mp ((h i₀).map continuous_subtype_val) }
  intro x hx
  have H (i) : (x i₀).1 = (x i).1 := by
    obtain ⟨j, h, h'⟩ := exists_ge_ge i₀ i
    rw [← hx h, ← hx h']
    rfl
  obtain ⟨y, hy⟩ := hr (x i₀).1 (fun i => H i ▸ (x i).2)
  exact ⟨y, fun i => Subtype.ext (hy.trans (H i))⟩

end

end TopTower
end OAI.NumberTheory.Transcendence

/-!
## Spectral limits give coherent site towers

Take compact open bases and neighborhoods under a basic open to be
all compact opens at later stages mapping in to it.
-/

namespace OAI.NumberTheory.Transcendence.TopTower

variable {I : Type*} [Preorder I] (T : TopTower.{0,0} I)

abbrev siteTower : SiteTower I where
  obj i := TopSite (T.obj i)
  tip := TopSite T.tip
  step h := TopSite.map (T.step h)
  proj i := TopSite.map (T.proj i)
  step_refl i := by rw [T.step_refl]; exact TopSite.geom_ext (fun _ => rfl)
  step_trans h h' := by rw [T.step_trans h h']; exact TopSite.geom_ext (fun _ => rfl)
  step_proj h := TopSite.geom_ext (T.step_proj_apply h)

open Sh

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {U : Opens X} {V : Opens Y}

/-- Piece between topological charts. -/
def opensPiece {f : C(Y, X)} (h : MapsTo f V U) :
    Piece (TopSite.map f) ((TopSite X).yon U) ((TopSite Y).yon V) :=
  Piece.chart ⟨fun _ hy => ⟨h hy.down⟩, fun _ _ _ => trivial⟩

private lemma total_ext {x y : ((TopSite X).yon U).Total} (h : x.1 = y.1) : x = y := by
  obtain ⟨_, ⟨_⟩⟩ := x; obtain ⟨_, ⟨_⟩⟩ := y; cases h; rfl

private def openHom {A : Sh (TopSite X)} (h : ∀ x, A x → x ∈ U) :
    A.Hom ((TopSite X).yon U) :=
  ⟨fun x a => ⟨h x a⟩, fun _ _ _ => TopSite.over_good (.id _) U _⟩

end

def basisPred (i : I) (U : Sh (T.siteTower.obj i)) : Prop :=
  ∃ u : Opens (T.obj i), IsCompact (u : Set (T.obj i)) ∧ U = (TopSite (T.obj i)).yon u

structure Nbhd {i} (u : Opens (T.obj i)) {j} (h : i ≤ j) where
  v : Opens (T.obj j)
  compact : IsCompact (v : Set (T.obj j))
  maps : MapsTo (T.step h) v u

namespace IsSpectralLimit
open Spectral

variable [IsDirectedOrder I] {T} (L : T.IsSpectralLimit) {i : I} (u : Opens (T.obj i))

include L in
/-- Covers descent: sieve-like condition on neighborhoods across stages. -/
private theorem finite_cover (hu : IsCompact (u : Set (T.obj i))) {b : I} (hb : i ≤ b)
    (r : ∀ {j} {h : i ≤ j}, T.Nbhd u h → Prop)
    (stable : ∀ {j k} {h : i ≤ j} (e : j ≤ k)
      (s : T.Nbhd u h) (t : T.Nbhd u (h.trans e)),
      MapsTo (T.step e) t.v s.v → r s → r t)
    (cover : ∀ x, T.proj i x ∈ u →
      ∃ j, ∃ h : i ≤ j, ∃ s : T.Nbhd u h, T.proj j x ∈ s.v ∧ r s) :
    ∃ k, ∃ e : b ≤ k, ∃ n, ∃ t : Fin n → T.Nbhd u (hb.trans e),
      (∀ l, r (t l)) ∧ (∀ x, T.step (hb.trans e) x ∈ u → ∃ l, x ∈ (t l).v) := by
  let O (j) (h : i ≤ j) := fun s : {s : T.Nbhd u h // r s} => (s.1.v : Set (T.obj j))
  let A (j) (h : i ≤ j) := T.step h ⁻¹' (u : Set (T.obj i)) ∩ (⋃ s, O j h s)ᶜ
  obtain ⟨k, e, h⟩ : ∃ k, ∃ e : b ≤ k, A k (hb.trans e) = ∅ := by
    have := L.obj
    apply L.detect_empty A _ _ _ hb
    · exact fun j h => ((isPatchClosed_of_isOpen u.isOpen hu).preimage (L.step h)).inter
        (isPatchClosed_of_isClosed (isOpen_iUnion (fun s => s.1.v.isOpen)).isClosed_compl)
    · intro j k h e x hx
      refine ⟨?_, ?_⟩
      · simpa using hx.1
      intro hmem
      obtain ⟨⟨s, hs⟩, hx'⟩ := mem_iUnion.mp hmem
      let t : T.Nbhd u (h.trans e) :=
        ⟨Opens.comap (T.step e) s.v,
          (L.step e).isCompact_preimage_of_isOpen s.v.isOpen s.compact,
          fun y hy => T.step_step h e y ▸ s.maps hy⟩
      exact hx.2 (mem_iUnion.mpr ⟨⟨t, stable e s t (fun _ h => h) hs⟩, hx'⟩)
    · intro x hx
      obtain ⟨j, h, s, hx', hs⟩ := cover x (by simpa using (hx i le_rfl).1)
      exact (hx j h).2 (mem_iUnion.mpr ⟨⟨s, hs⟩, hx'⟩)
  obtain ⟨t, ht⟩ := ((L.step (hb.trans e)).isCompact_preimage_of_isOpen u.isOpen hu).elim_finite_subcover
    (O k (hb.trans e)) (fun s => s.1.v.isOpen) (sdiff_eq_empty.mp h)
  let g := (Fintype.equivFin t).symm
  refine ⟨k, e, _, fun l => (g l).1.1, fun l => (g l).1.2, fun x hx => ?_⟩
  obtain ⟨s, hs, hx'⟩ := mem_iUnion₂.mp (ht hx)
  refine ⟨g.symm ⟨s, hs⟩, ?_⟩
  beta_reduce
  rw [g.apply_symm_apply]; exact hx'

include L in
theorem withBasis : T.siteTower.WithBasis T.basisPred := by
  rintro i U ⟨u, hu, rfl⟩
  have := L.obj
  refine ⟨{
    N := fun h => T.Nbhd u h
    V := fun s => (TopSite (T.obj _)).yon s.v
    map := fun s => opensPiece s.maps
    mem := fun s => ⟨_, s.compact, rfl⟩
    inter := ?_
    germ := ?_
    compact := ?_ }⟩
  · intro j h s t
    let r : T.Nbhd u h := ⟨s.v ⊓ t.v, QuasiSeparatedSpace.inter_isCompact _ _ s.v.isOpen
      s.compact t.v.isOpen t.compact, fun _ h => s.maps h.1⟩
    refine ⟨r, openHom (fun _ h => h.down.1), openHom (fun _ h => h.down.2),
      fun _ _ => rfl, fun _ _ => rfl, ?_⟩
    rintro p ⟨x⟩ ⟨y⟩ -
    exact ⟨⟨x, y⟩, ⟨rfl, rfl⟩, by rintro ⟨_⟩ -; rfl⟩
  · intro j h S W a b p x
    change Opens (T.obj j) at S
    change Opens T.tip at W
    obtain ⟨k, e, v, ho, hc, hx, hv, hW⟩ := L.refine (x := p)
      (S.isOpen.mem_nhds (b.app p x).down) (W.isOpen.mem_nhds x.down)
    let s : T.Nbhd u (h.trans e) := ⟨⟨v, ho⟩, hc, fun y hy => by
      rw [← T.step_step]
      exact (a.app _ ⟨hv hy⟩).down⟩
    exact ⟨k, e, s, opensPiece hv, openHom (fun _ h => hW h.down), ⟨hx⟩,
      fun z => total_ext (T.step_step h e z.1), fun q _ => total_ext (T.step_proj_apply e q).symm,
      rfl⟩
  · intro b hb r stable cover
    obtain ⟨k, e, n, t, ht, h⟩ := L.finite_cover u hu hb r
      (fun {_ _ h} e s t g => stable e s t (opensPiece g)
        (fun z => total_ext (T.step_step h e z.1)))
      (fun x hx => by
        obtain ⟨j, h, s, y, hr, -⟩ := cover x ⟨hx⟩
        exact ⟨j, h, s, y.down, hr⟩)
    refine ⟨k, e, n, t, ht, fun p x => ?_⟩
    obtain ⟨l, hl⟩ := h p x.down
    exact ⟨l, ⟨hl⟩, rfl⟩

include L in
theorem coherent : T.siteTower.Coherent := by
  refine ⟨_, L.withBasis, fun i => ?_⟩
  have := L.obj i
  exact ⟨(TopSite (T.obj i)).yon ⊤, ⟨⊤, isCompact_univ, rfl⟩,
    fun _ => ⟨⟨⟨⟨trivial⟩⟩, fun _ => rfl⟩⟩⟩

end IsSpectralLimit
end OAI.NumberTheory.Transcendence.TopTower

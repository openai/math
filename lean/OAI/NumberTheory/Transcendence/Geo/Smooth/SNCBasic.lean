module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCDefs
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Smooth

/-! # Basic properties of relative strict normal crossings

Local predicate `f.SNCAt x D`, stability and locality of `f.SNC D`.
Includes an affine criterion, Cartier property and a basic spreading-out lemma.
-/

@[expose] public section
noncomputable section

open CategoryTheory Filter Topology
open scoped nonZeroDivisors

namespace AlgebraicGeometry.Scheme.Hom

open IdealSheafData

universe u

variable {X Y S T : Scheme.{u}} {ι κ : Type*}

abbrev active (x : X) (D : ι → X.IdealSheafData) :=
  {i // x ∈ (D i).support}

/-- Relative strict normal crossings at a point. -/
structure SNCAt (f : X ⟶ S) (x : X) (D : ι → X.IdealSheafData) : Prop where
  finite : Finite ι
  fgAt (i : ι) : FGAt x (D i).stalk
  coord : ∃ z : active x D → X.Os x, f.Coord x z ∧
    ∀ i : active x D, (D i).stalk x = Ideal.span {z i}

variable {f : X ⟶ S} {x : X} {D : ι → X.IdealSheafData}

lemma SNC.sncAt (h : f.SNC D) (x : X) : f.SNCAt x D :=
  ⟨h.finite, fun i ↦ (h.fg i).fgAt x, h.coord x⟩

lemma SNCAt.smoothAt (h : f.SNCAt x D) : f.SmoothAt x :=
  let ⟨_, hc, _⟩ := h.coord
  hc.smoothAt

lemma snc_iff [Finite ι] : f.SNC D ↔ ∀ x, f.SNCAt x D :=
  ⟨SNC.sncAt, fun h ↦ ⟨inferInstance,
    smooth_iff_forall_smoothAt.mpr (fun x ↦ (h x).smoothAt),
    fun i ↦ fg_iff.mpr (fun x ↦ (h x).fgAt i), fun x ↦ (h x).coord⟩⟩

lemma sncAt_empty [IsEmpty ι] : f.SNCAt x D ↔ f.SmoothAt x :=
  ⟨SNCAt.smoothAt, fun h ↦
    ⟨inferInstance, isEmptyElim, isEmptyElim, coord_empty.mpr h, isEmptyElim⟩⟩

lemma snc_empty [IsEmpty ι] : f.SNC D ↔ Smooth f := by
  simp only [snc_iff, sncAt_empty, smooth_iff_forall_smoothAt]

private lemma fg_inactive {I : X.IdealSheafData} (hi : x ∉ I.support) :
    FGAt x I.stalk := by
  have ht : I.stalk x = ⊤ :=
    not_ne_iff.mp ((mem_support_iff_stalk_ne_top I).not.mp hi)
  exact (fgAt_top x).congr (((I.qcAt_stalk x).eventually_top ht).mono fun _ ↦ Eq.symm)

lemma SNCAt.of_coord [Finite ι] (fg : ∀ i : active x D, FGAt x (D i).stalk)
    {z : κ → X.Os x} (hc : f.Coord x z)
    {e : active x D → κ} (he : Function.Injective e)
    (hz : ∀ i : active x D, (D i).stalk x = Ideal.span {z (e i)}) :
    f.SNCAt x D := by
  refine ⟨inferInstance, fun i ↦ ?_, _, hc.restrict he, hz⟩
  by_cases hi : x ∈ (D i).support
  · exact fg ⟨i, hi⟩
  · exact fg_inactive hi

lemma SNCAt.of_inactive [Finite ι] (hi : ∀ i, x ∉ (D i).support)
    (hf : f.SmoothAt x) : f.SNCAt x D := by
  have : IsEmpty (active x D) := ⟨fun i ↦ hi _ i.property⟩
  exact ⟨inferInstance, fun i ↦ fg_inactive (hi i), isEmptyElim, coord_empty.mpr hf,
    isEmptyElim⟩

variable {E : κ → X.IdealSheafData}

lemma SNCAt.of_stalk_eq [Finite κ] (h : f.SNCAt x D)
    (fg : ∀ i : active x E, FGAt x (E i).stalk)
    {e : active x E → ι} (he : Function.Injective e)
    (heq : ∀ i : active x E, (E i).stalk x = (D (e i)).stalk x) :
    f.SNCAt x E := by
  obtain ⟨z, hc, hz⟩ := h.coord
  have ha (i : active x E) : x ∈ (D (e i)).support := by
    rw [mem_support_iff_stalk_ne_top, ← heq, ← mem_support_iff_stalk_ne_top]
    exact i.property
  exact of_coord fg hc (e := fun i ↦ ⟨_, ha i⟩)
    (fun _ _ hij ↦ he (congrArg Subtype.val hij)) fun i ↦ (heq i).trans (hz ⟨_, ha i⟩)

lemma SNCAt.of_eventually_eq [Finite κ] (h : f.SNCAt x D)
    {e : active x E → ι} (he : Function.Injective e)
    (heq : ∀ i : active x E, ∀ᶠ y in 𝓝 x, (E i).stalk y = (D (e i)).stalk y) :
    f.SNCAt x E :=
  h.of_stalk_eq (fun i ↦ (h.fgAt _).congr ((heq i).mono fun _ ↦ Eq.symm))
    he fun i ↦ (heq i).self_of_nhds

lemma SNCAt.restrict (h : f.SNCAt x D) {e : κ → ι} (he : Function.Injective e) :
    f.SNCAt x (D ∘ e) := by
  have := h.finite
  have := Finite.of_injective _ he
  exact h.of_eventually_eq (he.comp Subtype.val_injective) fun _ ↦ .of_forall fun _ ↦ rfl

lemma SNC.restrict (h : f.SNC D) {e : κ → ι} (he : Function.Injective e) :
    f.SNC (D ∘ e) := by
  have := h.finite
  have := Finite.of_injective _ he
  exact snc_iff.mpr fun x ↦ (h.sncAt x).restrict he

lemma SNCAt.of_raw [Finite ι] (z : κ → X.Raw)
    (hc : f.Coord x (fun i ↦ z i x)) (hz : ∀ i, X.RegAt x (z i))
    {e : active x D → κ} (he : Function.Injective e)
    (h : ∀ i : active x D, ∀ᶠ y in 𝓝 x, (D i).stalk y = Ideal.span {z (e i) y}) :
    f.SNCAt x D :=
  of_coord (fun i ↦ (fgAt_span_singleton (hz _)).congr ((h i).mono fun _ ↦ Eq.symm))
    hc he fun i ↦ (h i).self_of_nhds

lemma SNCAt.exists_raw (h : f.SNCAt x D) :
    ∃ z : active x D → X.Raw,
      ∀ᶠ y in 𝓝 x, f.Coord y (fun i ↦ z i y) ∧
        (∀ i : active x D, X.RegAt y (z i) ∧ (D i).stalk y = Ideal.span {z i y}) ∧
        (∀ i, y ∈ (D i).support → x ∈ (D i).support) := by
  have := h.finite
  obtain ⟨t, hc, ht⟩ := h.coord
  choose z hz ez using fun i ↦ X.exists_regAt (t i)
  rw [← funext ez] at hc ht
  refine ⟨z, ?_⟩
  rw [eventually_and, eventually_and, eventually_all, eventually_all]
  refine ⟨hc.eventually z hz, fun i ↦ (hz i).eventually.and
    ((h.fgAt i).eventually_eq (fgAt_span_singleton (hz i)) (ht i)), fun i ↦ ?_⟩
  by_cases hx : x ∈ (D i).support
  · exact .of_forall fun _ _ ↦ hx
  · exact mem_of_superset ((D i).support.isClosed.isOpen_compl.mem_nhds hx)
      fun _ hy hy' ↦ (hy hy').elim

lemma SNCAt.eventually (h : f.SNCAt x D) : ∀ᶠ y in 𝓝 x, f.SNCAt y D := by
  have := h.finite
  obtain ⟨z, hz⟩ := h.exists_raw
  have hg := eventually_all.mpr fun i ↦ (h.fgAt i).eventually
  filter_upwards [hz, hg] with y hy hf
  let e (i : active y D) : active x D := ⟨i, hy.2.2 i i.property⟩
  exact of_coord (fun i ↦ hf i) hy.1 (e := e)
    (fun _ _ hij ↦ Subtype.ext (congrArg (fun i : active x D ↦ i.val) hij)) fun i ↦ (hy.2.1 (e i)).2

lemma isOpen_sncAt : IsOpen {x | f.SNCAt x D} :=
  isOpen_iff_mem_nhds.mpr fun _ ↦ SNCAt.eventually

variable {g : S ⟶ T}

lemma SNCAt.postcomp (h : f.SNCAt x D) (hg : g.SmoothAt (f x)) :
    (f ≫ g).SNCAt x D :=
  let ⟨z, hc, hz⟩ := h.coord
  ⟨h.finite, h.fgAt, z, hc.postcomp hg, hz⟩

lemma SNCAt.of_postcomp (h : (f ≫ g).SNCAt x D) (hg : g.EtaleAt (f x)) :
    f.SNCAt x D :=
  let ⟨z, hc, hz⟩ := h.coord
  ⟨h.finite, h.fgAt, z, hc.of_postcomp hg, hz⟩

lemma SNC.postcomp (h : f.SNC D) (g : S ⟶ T) [Smooth g] :
    (f ≫ g).SNC D :=
  have := h.finite
  snc_iff.mpr fun x ↦ (h.sncAt x).postcomp (g.smoothAt _)

lemma SNC.of_postcomp (h : (f ≫ g).SNC D) [Etale g] :
    f.SNC D :=
  have := h.finite
  snc_iff.mpr fun x ↦ (h.sncAt x).of_postcomp (g.etaleAt _)

variable {i : Y ⟶ X} {p : Y ⟶ T} {y : Y}

/-- Active labels for the pullback family. -/
def activeComap (i : Y ⟶ X) (y : Y) (D : ι → X.IdealSheafData) :
    active y (fun k ↦ (D k).comap i) ≃ active (i y) D :=
  Equiv.subtypeEquivRight fun k ↦ by rw [support_comap]; rfl

private lemma fg_comap {I : X.IdealSheafData} (h : FGAt (i y) I.stalk) :
    FGAt y (I.comap i).stalk :=
  (h.comap i y).congr (.of_forall fun _ ↦ (stalk_comap ..).symm)

lemma SNCAt.comap_of_coord (h : f.SNCAt (i y) D)
    (hc : ∀ z : active (i y) D → X.Os (i y),
      f.Coord (i y) z → p.Coord y (i.mapOs y ∘ z)) :
    p.SNCAt y (fun k ↦ (D k).comap i) := by
  have := h.finite
  obtain ⟨z, hz, ez⟩ := h.coord
  refine of_coord (fun k ↦ fg_comap (h.fgAt k)) (hc z hz)
    (activeComap i y D).injective fun k ↦ ?_
  have hk : (D k).stalk (i y) = _ := ez (activeComap i y D k)
  rw [stalk_comap, hk, Ideal.map_span, Set.image_singleton]
  rfl

lemma SNCAt.precomp (h : f.SNCAt (i y) D) (hi : i.SmoothAt y) :
    (i ≫ f).SNCAt y (fun k ↦ (D k).comap i) :=
  h.comap_of_coord fun _ hc ↦ hc.precomp hi

lemma SNC.precomp (h : f.SNC D) (i : Y ⟶ X) [Smooth i] :
    (i ≫ f).SNC (fun k ↦ (D k).comap i) :=
  have := h.finite
  snc_iff.mpr fun y ↦ (h.sncAt (i y)).precomp (i.smoothAt y)

variable {j : T ⟶ S}

lemma SNCAt.baseChange (sq : IsPullback i p f j) (h : f.SNCAt (i y) D) :
    p.SNCAt y (fun k ↦ (D k).comap i) :=
  h.comap_of_coord fun _ hc ↦ hc.baseChange sq

lemma SNC.baseChange (sq : IsPullback i p f j) (h : f.SNC D) :
    p.SNC (fun k ↦ (D k).comap i) :=
  have := h.finite
  snc_iff.mpr fun y ↦ (h.sncAt (i y)).baseChange sq

lemma SNCAt.of_comap_bijective
    (h : p.SNCAt y (fun k ↦ (D k).comap i)) (hi : Function.Bijective (i.mapOs y))
    (fg : ∀ k, FGAt (i y) (D k).stalk)
    (hc : ∀ z : active (i y) D → X.Os (i y),
      p.Coord y (i.mapOs y ∘ z) → f.Coord (i y) z) :
    f.SNCAt (i y) D := by
  obtain ⟨z, hz, ez⟩ := h.coord
  let e := (activeComap i y D).symm
  choose t et using fun k ↦ hi.surjective (z (e k))
  have et' : i.mapOs y ∘ t = z ∘ e := funext et
  refine ⟨h.finite, fg, t, hc t (et'.symm ▸ hz.reindex e), fun k ↦ ?_⟩
  have hk : ((D k).comap i).stalk y = Ideal.span {z (e k)} := ez (e k)
  rw [← Ideal.comap_map_of_bijective _ hi (I := (D k).stalk _), ← stalk_comap, hk, ← et k,
    ← Set.image_singleton, ← Ideal.map_span,
    Ideal.comap_map_of_bijective _ hi]

lemma SNCAt.of_open (h : (i ≫ f).SNCAt y (fun k ↦ (D k).comap i)) [IsOpenImmersion i] :
    f.SNCAt (i y) D :=
  h.of_comap_bijective (ConcreteCategory.bijective_of_isIso (i.stalkMap y))
    (fun k ↦ (fgAt_comap_iff ..).mp (h.fgAt k)) fun _ hc ↦ hc.of_open

lemma sncAt_iff_open (i : Y ⟶ X) [IsOpenImmersion i] (y : Y) :
    f.SNCAt (i y) D ↔ (i ≫ f).SNCAt y (fun k ↦ (D k).comap i) :=
  ⟨fun h ↦ h.precomp (i.smoothAt y), fun h ↦ h.of_open⟩

lemma snc_iff_on [Finite ι] (U : X.Opens) :
    (U.ι ≫ f).SNC (fun k ↦ (D k).comap U.ι) ↔ ∀ x ∈ U, f.SNCAt x D := by
  rw [snc_iff]
  exact ⟨fun h x hx ↦ (h ⟨x, hx⟩).of_open, fun h y ↦
    (sncAt_iff_open ..).mp (h _ y.property)⟩

lemma SNCAt.nhds (h : f.SNCAt x D) :
    ∃ U : X.Opens, x ∈ U ∧ (U.ι ≫ f).SNC (fun k ↦ (D k).comap U.ι) :=
  have := h.finite
  ⟨⟨_, isOpen_sncAt⟩, h, (snc_iff_on _).mpr fun _ hy ↦ hy⟩

lemma snc_iff_openCover [Finite ι] (𝒰 : X.OpenCover) :
    f.SNC D ↔ ∀ a, ((𝒰.f a) ≫ f).SNC (fun k ↦ (D k).comap (𝒰.f a)) := by
  refine ⟨fun h _ ↦ h.precomp _, fun h ↦ snc_iff.mpr fun x ↦ ?_⟩
  obtain ⟨a, y, rfl⟩ := 𝒰.exists_eq x
  exact ((h a).sncAt y).of_open

section Cartier

open MvPolynomial

variable {R A : Type*} [CommRing R] [CommRing A] {a : R →+* A} {z : ι → A}

lemma _root_.RingHom.FinitePresentation.eval₂Hom [Finite ι]
    (fp : a.FinitePresentation) (z : ι → A) :
    (MvPolynomial.eval₂Hom a z).FinitePresentation :=
  RingHom.FinitePresentation.of_comp_finiteType C
    (by rwa [eval₂Hom_comp_C])
    (by rw [← MvPolynomial.algebraMap_eq, RingHom.finiteType_algebraMap]; infer_instance)

lemma _root_.RingHom.FormalChart.etale [Finite ι]
    (h : a.FormalChart z) (fp : a.FinitePresentation) :
    (eval₂Hom a z).Etale :=
  letI := (eval₂Hom a z).toAlgebra
  ⟨h, fp.eval₂Hom z⟩

lemma SNCAt.principal (h : f.SNCAt x D) (k : ι) :
    PrincipalCartier ((D k).stalk x) := by
  by_cases hk : (D k).stalk x = ⊤
  · exact hk.symm ▸ PrincipalCartier.top
  · let i : active x D := ⟨k, (mem_support_iff_stalk_ne_top _).mpr hk⟩
    obtain ⟨w, hw, ew⟩ := h.coord
    exact ⟨w i, hw.mem_nonZeroDivisors i, ew i⟩

lemma SNC.isCartier (h : f.SNC D) (k : ι) : (D k).IsCartier :=
  ⟨h.fg k, fun x ↦ (h.sncAt x).principal k⟩

end Cartier

def activeSum (x : X) (D : ι → X.IdealSheafData) (E : κ → X.IdealSheafData) :
    active x (Sum.elim D E) ≃ active x D ⊕ active x E where
  toFun
    | ⟨.inl k, h⟩ => .inl ⟨k, h⟩
    | ⟨.inr k, h⟩ => .inr ⟨k, h⟩
  invFun
    | .inl k => ⟨.inl k, k.property⟩
    | .inr k => ⟨.inr k, k.property⟩
  left_inv := by rintro ⟨_ | _, _⟩ <;> rfl
  right_inv := by rintro (_ | _) <;> rfl

variable {B : κ → S.IdealSheafData}

lemma SNCAt.comp (hf : f.SNCAt x D) (hg : g.SNCAt (f x) B) :
    (f ≫ g).SNCAt x (Sum.elim (fun k ↦ (B k).comap f) D) := by
  have := hf.finite
  have := hg.finite
  obtain ⟨z, hz, ez⟩ := hf.coord
  obtain ⟨w, hw, ew⟩ := hg.coord
  let a := activeComap f x B
  refine of_coord ?_ (hz.comp (hw.reindex a)) (activeSum ..).injective ?_
  · rintro ⟨k | k, _⟩
    · exact fg_comap (hg.fgAt k)
    · exact hf.fgAt k
  · rintro ⟨k | k, h⟩
    · have hk : (B k).stalk (f x) = _ := ew (a ⟨k, h⟩)
      change ((B k).comap f).stalk x = _
      rw [stalk_comap, hk, Ideal.map_span, Set.image_singleton]
      rfl
    · exact ez ⟨k, h⟩

lemma SNC.comp (hf : f.SNC D) (hg : g.SNC B) :
    (f ≫ g).SNC (Sum.elim (fun k ↦ (B k).comap f) D) :=
  have := hf.finite
  have := hg.finite
  snc_iff.mpr fun x ↦ (hf.sncAt x).comp (hg.sncAt (f x))

lemma SNCAt.exists_affine (h : f.SNCAt x D) {U : S.Opens} (hU : IsAffineOpen U)
    (hx : f x ∈ U) {W : X.Opens} (hxW : x ∈ W) :
    ∃ (V : X.affineOpens) (e : V.1 ≤ f ⁻¹ᵁ U) (z : active x D → Γ(X, V)),
      x ∈ V.1 ∧ V.1 ≤ W ∧
      (f.appLE U V e).hom.FinitePresentation ∧ (f.appLE U V e).hom.FormalCoord z ∧
      (∀ k : active x D, (D k).ideal V = Ideal.span {z k}) ∧
      (∀ k, x ∉ (D k).support → (D k).ideal V = ⊤) := by
  have := h.finite
  obtain ⟨z, hz⟩ := h.exists_raw
  obtain ⟨V, hxV, hV⟩ := exists_affine_nhds
    (hz.and (show ∀ᶠ y in 𝓝 x, y ∈ W ⊓ f ⁻¹ᵁ U from
      (W ⊓ f ⁻¹ᵁ U).isOpen.mem_nhds ⟨hxW, hx⟩))
  have hr (k) : X.RegOn V.1 (z k) := fun y hy ↦ ((hV y hy).1.2.1 k).1
  have e : V.1 ≤ f ⁻¹ᵁ U := fun y hy ↦ (hV y hy).2.2
  obtain ⟨fp, hc⟩ := (f.forall_coord_iff_affine_raw hU V.property e z hr).mp
    fun y hy ↦ (hV y hy).1.1
  refine ⟨V, e, _, hxV, fun y hy ↦ (hV y hy).2.1, fp, hc,
    fun k ↦ ideal_ext V.property fun y hy ↦ ?_,
    fun k hk ↦ ideal_ext V.property fun y hy ↦ ?_⟩
  · rw [map_germOs_ideal, Ideal.map_span, Set.image_singleton, RegOn.germOs_sectionOf]
    exact ((hV y hy).1.2.1 k).2
  · rw [map_germOs_ideal, Ideal.map_top]
    exact not_ne_iff.mp ((mem_support_iff_stalk_ne_top _).not.mp
      (mt ((hV y hy).1.2.2 k) hk))

lemma SNCAt.of_affine [Finite ι] [Finite κ] {U : S.Opens} (hU : IsAffineOpen U)
    (V : X.affineOpens) (hx : x ∈ V.1) (e : V.1 ≤ f ⁻¹ᵁ U)
    {z : κ → Γ(X, V)}
    (fp : (f.appLE U V e).hom.FinitePresentation)
    (hc : (f.appLE U V e).hom.FormalCoord z)
    {a : active x D → κ} (ha : Function.Injective a)
    (hz : ∀ k : active x D, (D k).ideal V = Ideal.span {z (a k)}) :
    f.SNCAt x D := by
  refine of_coord ?_ ((f.forall_coord_iff_affine hU V.property e z).mpr ⟨fp, hc⟩ x hx) ha ?_
  · intro k
    refine ((fg_ideal_iff V).mp ?_) x hx
    rw [hz]
    exact Submodule.fg_span_singleton _
  · intro k
    rw [← map_germOs_ideal _ V x hx, hz, Ideal.map_span, Set.image_singleton]

section spread

/-! Descent through morphisms inducing isomorphisms on stalks,
for spreading out the SNC property. -/

open Scheme.pt

variable {A : Type u} [CommRing A] [IsLocalRing A]

lemma pt_ext_of_surjective (hf : Function.Surjective (f.mapOs x))
    {a b : X.pt A} (ha : a.support = x) (hb : b.support = x) (he : f.pt a = f.pt b) :
    a = b := by
  apply eq_of_evalOs' _ _ _ ha hb
  have hc : (a.evalOs' x ha).comp (f.mapOs x) = (b.evalOs' x hb).comp (f.mapOs x) := by
    apply ptOs_map_injective
    rw [← Scheme.pt.map_map, ← Scheme.pt.map_map, ← pt_ptOs, ← pt_map, ← pt_map,
      ptOs_map_evalOs', ptOs_map_evalOs', he]
  exact RingHom.ext fun z ↦ by obtain ⟨r, rfl⟩ := hf z; exact RingHom.congr_fun hc r

lemma pt_lift_of_bijective (hf : Function.Bijective (f.mapOs x))
    {r : S.pt A} (hr : r.support = f x) :
    ∃ a : X.pt A, a.support = x ∧ f.pt a = r := by
  let h := r.evalOs' _ hr
  let g := h.comp (RingEquiv.ofBijective _ hf).symm.toRingHom
  have : IsLocalHom (RingEquiv.ofBijective _ hf).symm.toRingHom :=
    .of_surjective _ (RingEquiv.ofBijective _ hf).symm.surjective
  have : IsLocalHom g := by unfold g; infer_instance
  have hc : g.comp (f.mapOs x) = h :=
    RingHom.ext fun z ↦ congrArg h ((RingEquiv.ofBijective _ hf).symm_apply_apply z)
  exact ⟨(X.ptOs x).map g, by rw [Scheme.pt.support_map, support_ptOs],
    by rw [pt_map, pt_ptOs, Scheme.pt.map_map, hc]; exact ptOs_map_evalOs' ..⟩

omit [IsLocalRing A] in
private lemma sqPt (sq : IsPullback i p f j) (a : Y.pt A) :
    j.pt (p.pt a) = f.pt (i.pt a) := by
  rw [← pt_comp, ← pt_comp, sq.w]

private lemma sqPt_ext (sq : IsPullback i p f j)
    {t : T} (hj : Function.Surjective (j.mapOs t)) {a b : Y.pt A}
    (ha : p a.support = t) (hb : p b.support = t) (he : i.pt a = i.pt b) :
    a = b := by
  have hp : p.pt a = p.pt b :=
    pt_ext_of_surjective hj ha hb (by rw [sqPt sq, sqPt sq, he])
  exact Scheme.pt.ext (sq.hom_ext (congrArg Scheme.pt.hom he) (congrArg Scheme.pt.hom hp))

private lemma sqLift (sq : IsPullback i p f j)
    {t : T} (hj : Function.Bijective (j.mapOs t)) {x : X} (hx : f x = j t) :
    ∃ a : Y.pt (X.Os x), p a.support = t ∧ i.pt a = X.ptOs x := by
  obtain ⟨r, hr, he⟩ := pt_lift_of_bijective hj (r := f.pt (X.ptOs x))
    (by rw [support_pt, support_ptOs, hx])
  let a : Y.pt (X.Os x) := ⟨sq.lift _ _ (congrArg Scheme.pt.hom he.symm)⟩
  have hp : p.pt a = r := Scheme.pt.ext (sq.lift_snd ..)
  exact ⟨a, by rw [← support_pt, hp, hr], Scheme.pt.ext (sq.lift_fst ..)⟩

lemma bijective_mapOs_baseChange (sq : IsPullback i p f j)
    (hj : Function.Bijective (j.mapOs (p y))) : Function.Bijective (i.mapOs y) := by
  obtain ⟨a, hp, hi⟩ := sqLift sq hj (x := i y) (by rw [← comp_apply, sq.w]; rfl)
  have he : a.map (i.mapOs y) = Y.ptOs y :=
    sqPt_ext sq hj.surjective (by rw [Scheme.pt.support_map, hp]) (by rw [support_ptOs])
      (by rw [pt_map, hi, pt_ptOs])
  have hs : a.support = y := by rw [← Scheme.pt.support_map a (i.mapOs y), he, support_ptOs]
  have h₁ : (a.evalOs' y hs).comp (i.mapOs y) = RingHom.id _ := by
    apply ptOs_map_injective (i y)
    rw [← Scheme.pt.map_map, ← pt_ptOs, ← pt_map, ptOs_map_evalOs', hi, Scheme.pt.map_id]
  have h₂ : (i.mapOs y).comp (a.evalOs' y hs) = RingHom.id _ := by
    apply ptOs_map_injective y
    rw [← Scheme.pt.map_map, ptOs_map_evalOs', he, Scheme.pt.map_id]
  exact Function.bijective_iff_has_inverse.mpr
    ⟨a.evalOs' y hs, RingHom.congr_fun h₁, RingHom.congr_fun h₂⟩

lemma faithfullyFlat_mapOs (f : X ⟶ S) [Flat f] (x : X) :
    (f.mapOs x).FaithfullyFlat := by
  let := (f.mapOs x).toAlgebra
  have : Module.Flat (S.Os (f x)) (X.Os x) := Flat.stalkMap _ _
  have : IsLocalHom (algebraMap (S.Os (f x)) (X.Os x)) :=
    inferInstanceAs (IsLocalHom (f.mapOs x))
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

lemma bijective_mapOs_flat (f : X ⟶ S) [Flat f] [SurjectiveOnStalks f] (x : X) :
    Function.Bijective (f.mapOs x) :=
  ⟨(f.faithfullyFlat_mapOs x).injective, SurjectiveOnStalks.stalkMap_surjective f x⟩

lemma bijective_mapOs_localization {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (M : Submonoid R) [IsLocalization M B] (x : Sp B) :
    Function.Bijective ((Sp.map (algebraMap R B)).mapOs x) := by
  have : IsPreimmersion (Sp.map (algebraMap R B)) := .of_isLocalization M
  have : Flat (Sp.map (algebraMap R B)) := by
    refine Flat.SpecMap_iff.mpr ?_
    change (algebraMap R B).Flat
    unfold RingHom.Flat
    rw [toAlgebra_algebraMap]
    exact IsLocalization.flat B M
  exact bijective_mapOs_flat _ _

lemma Coord.of_baseChange_bijective (sq : IsPullback i p f j)
    (hj : Function.Bijective (j.mapOs (p y))) (fp : f.FPAt (i y))
    {z : ι → X.Os (i y)} (h : p.Coord y (i.mapOs y ∘ z)) :
    f.Coord (i y) z := by
  have hf : ((i ≫ f).mapOs y).FormalCoord (i.mapOs y ∘ z) := by
    rw [sq.w, comp_mapOs]
    exact h.formal.precomp (.of_bijective hj)
  rw [comp_mapOs] at hf
  exact ⟨fp, hf.of_postcomp_bijective (bijective_mapOs_baseChange sq hj)⟩

lemma SmoothAt.of_baseChange_bijective (sq : IsPullback i p f j)
    (hj : Function.Bijective (j.mapOs (p y))) (fp : f.FPAt (i y))
    (h : p.SmoothAt y) : f.SmoothAt (i y) :=
  (coord_empty (z := Empty.elim)).mp
    (Coord.of_baseChange_bijective sq hj fp (coord_empty.mpr h))

lemma Chart.of_baseChange_bijective (sq : IsPullback i p f j)
    (hj : Function.Bijective (j.mapOs (p y))) (fp : f.FPAt (i y))
    {z : ι → X.Os (i y)} (h : p.Chart y (i.mapOs y ∘ z)) :
    f.Chart (i y) z := by
  have hf : ((i ≫ f).mapOs y).FormalChart (i.mapOs y ∘ z) := by
    rw [sq.w, comp_mapOs]
    exact h.formal.precomp (.of_bijective hj)
  rw [comp_mapOs] at hf
  exact ⟨fp, hf.of_postcomp_bijective (bijective_mapOs_baseChange sq hj)⟩

lemma EtaleAt.of_baseChange_bijective (sq : IsPullback i p f j)
    (hj : Function.Bijective (j.mapOs (p y))) (fp : f.FPAt (i y))
    (h : p.EtaleAt y) : f.EtaleAt (i y) :=
  (chart_empty (z := Empty.elim)).mp
    (Chart.of_baseChange_bijective sq hj fp (chart_empty.mpr h))

lemma SNCAt.of_baseChange_bijective (sq : IsPullback i p f j)
    (hj : Function.Bijective (j.mapOs (p y))) (fp : f.FPAt (i y))
    (fg : ∀ k, FGAt (i y) (D k).stalk)
    (h : p.SNCAt y (fun k ↦ (D k).comap i)) :
    f.SNCAt (i y) D :=
  h.of_comap_bijective (bijective_mapOs_baseChange sq hj) fg
    fun _ ↦ Coord.of_baseChange_bijective sq hj fp

lemma SNC.sncAt_of_baseChange_bijective (sq : IsPullback i p f j)
    {t : T} (hj : Function.Bijective (j.mapOs t)) {x : X} (hx : f x = j t)
    (fp : f.FPAt x) (fg : ∀ k, FGAt x (D k).stalk)
    (h : p.SNC (fun k ↦ (D k).comap i)) :
    f.SNCAt x D := by
  obtain ⟨y, rfl, rfl⟩ := exists_preimage_of_isPullback sq _ _ hx
  exact (h.sncAt y).of_baseChange_bijective sq hj fp fg

lemma snc_restrict_iff [Finite ι] (U : S.Opens) :
    (f ∣_ U).SNC (fun k ↦ (D k).comap (f ⁻¹ᵁ U).ι) ↔
      ∀ x, f x ∈ U → f.SNCAt x D := by
  change _ ↔ ∀ x ∈ f ⁻¹ᵁ U, _
  rw [← snc_iff_on, ← (isPullback_morphismRestrict f U).w]
  exact ⟨fun h ↦ h.postcomp U.ι, fun h ↦ h.of_postcomp⟩

lemma exists_snc_restrict [Finite ι] [UniversallyClosed f] {s : S}
    (h : ∀ x, f x = s → f.SNCAt x D) :
    ∃ U : S.Opens, s ∈ U ∧ (f ∣_ U).SNC (fun k ↦ (D k).comap (f ⁻¹ᵁ U).ι) := by
  let U : S.Opens := ⟨(f '' {x | f.SNCAt x D}ᶜ)ᶜ,
    (f.isClosedMap _ isOpen_sncAt.isClosed_compl).isOpen_compl⟩
  exact ⟨U, fun ⟨x, hx, he⟩ ↦ hx (h _ he),
    (snc_restrict_iff _).mpr fun x hx ↦ by_contra fun hn ↦ hx ⟨x, hn, rfl⟩⟩

lemma SNC.exists_snc_restrict (sq : IsPullback i p f j)
    [UniversallyClosed f] [LocallyOfFinitePresentation f]
    (fg : ∀ k, (D k).FG)
    {t : T} (hj : Function.Bijective (j.mapOs t))
    (h : p.SNC (fun k ↦ (D k).comap i)) :
    ∃ U : S.Opens, j t ∈ U ∧ (f ∣_ U).SNC (fun k ↦ (D k).comap (f ⁻¹ᵁ U).ι) :=
  have := h.finite
  Hom.exists_snc_restrict fun x hx ↦
    h.sncAt_of_baseChange_bijective sq hj hx (f.fpAt x) (fun k ↦ (fg k).fgAt x)

end spread

end AlgebraicGeometry.Scheme.Hom

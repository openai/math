module

public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Coordinates
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Chart
public import OAI.NumberTheory.Transcendence.Geo.Ideal.AffineSpace
import OAI.NumberTheory.Transcendence.Geo.Smooth.A1

/-!
# Normal crossings in terms of maps to affine space

* Crossing charts (in terms of coordinates) give SNC.
* SNC gives crossing charts Zariski locally.
* NC iff crossing charts étale locally.
* Product equation for the boundary in crossing charts.

Here we mostly work over any reduced base.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}} {f : X ⟶ S} {D : Set X} {ι : Type}

open Scheme.IdealSheafData AffineSpace

lemma coord_open_iff (i : ι) (x : 𝔸(ι; S)) :
    x ∈ 𝔸(ι; S).basicOpen (coord S i) ↔ IsUnit (raw S i x) := by
  rw [raw_apply]
  exact Scheme.mem_basicOpen _ (coord S i) x trivial

lemma coord_closed_iff (i : ι) (x : 𝔸(ι; S)) :
    x ∉ 𝔸(ι; S).basicOpen (coord S i) ↔ x ∈ (coordIdeal S i).support := by
  rw [coord_open_iff, mem_support_iff_stalk_ne_top, stalk_coordIdeal, Ne,
    Ideal.span_singleton_eq_top]

namespace CrossingChart

variable {a : X ⟶ 𝔸(ι; S)} {J : Set ι}

lemma labels (h : CrossingChart f D a J) :
    f.SNC fun i : J => (coordIdeal S i.val).comap a := by
  have := h.finite
  have := h.etale
  rw [← h.over]
  exact ((snc_coordIdeal ι S).precomp a).restrict Subtype.val_injective

lemma supports (h : CrossingChart f D a J) (x : X) :
    x ∈ D ↔ ∃ i : J, x ∈ ((coordIdeal S i.val).comap a).support := by
  simp only [h.mem_iff, coord_closed_iff, mem_support_comap, Subtype.exists,
    exists_prop]

lemma snc (h : CrossingChart f D a J) : SNC f D :=
  ⟨_, _, h.labels, h.supports⟩

lemma precomp (h : CrossingChart f D a J) (p : Y ⟶ X) [Etale p] :
    CrossingChart (p ≫ f) (p ⁻¹' D) (p ≫ a) J :=
  have := h.etale
  ⟨h.finite, inferInstance, by rw [Category.assoc, h.over], fun y => h.mem_iff (p y)⟩

variable [IsReduced S]

lemma stalk [Fintype J] (h : CrossingChart f D a J) (x : X) :
    (boundaryIdeal D).stalk x = Ideal.span {∏ i : J, a.rawMap (raw S i.val) x} := by
  rw [boundaryIdeal_eq_prod h.labels h.supports, stalk_prod]
  simp_rw [stalk_comap_coordIdeal]
  rw [Ideal.prod_span_singleton]

lemma equation [Fintype J] (h : CrossingChart f D a J) (x : X) :
    (boundaryIdeal D).stalk x =
      Ideal.span {X.germOs ⊤ x trivial (∏ i : J, a.appTop (coord S i.val))} := by
  simp only [h.stalk, rawMap_apply, map_prod]

lemma isLogChart [Fintype ι] (h : CrossingChart f D a Set.univ) (x : X) :
    IsLogChart f D x (fun i => a.rawMap (raw S i) x) := by
  classical
  constructor
  · rw [← h.over, chart_iff]
    have := h.etale
    exact a.etaleAt x
  · rw [← (Equiv.Set.univ ι).prod_comp (fun i => a.rawMap (raw S i) x)]
    exact h.stalk x

end CrossingChart

open Filter Topology

section Charts

variable [Fintype ι] {x : X} {z : ι → X.Os x}

lemma IsLogChart.mem_iff (h : IsLogChart f D x z) (hD : IsClosed D) :
    x ∈ D ↔ ∃ i, ¬ IsUnit (z i) := by
  rw [← not_iff_not]
  push Not
  refine ⟨fun hx => h.isUnit_off hD hx, fun hu => ?_⟩
  rw [← mem_support_boundaryIdeal hD, mem_support_iff_stalk_ne_top, not_ne_iff,
    h.eqn, Ideal.span_singleton_eq_top]
  exact Finset.prod_induction _ _ (fun _ _ => IsUnit.mul) isUnit_one (fun _ _ => hu _)

lemma exists_crossingChart_on (hD : IsClosed D) (U : X.Opens) (w : ι → X.Raw)
    (hw : ∀ i, X.RegOn U (w i))
    (h : ∀ y ∈ U, IsLogChart f D y (fun i => w i y)) :
    ∃ a, CrossingChart (U.ι ≫ f) (U.ι ⁻¹' D) a Set.univ ∧
      ∀ i, a.rawMap (raw S i) = U.ι.rawMap (w i) := by
  obtain ⟨a, ha, he, hm⟩ := Scheme.Hom.exists_affineSpace_on_of_chart U w hw
    (fun y hy => (h y hy).chart)
  refine ⟨a, ⟨inferInstance, ha, he, ?_⟩, hm⟩
  intro x
  rw [Set.mem_preimage, (h (U.ι x) x.prop).mem_iff hD]
  apply exists_congr
  intro i
  simp only [Set.mem_univ, true_and]
  rw [coord_open_iff, ← isUnit_map_iff (a.mapOs x),
    ← a.rawMap_apply, hm, U.ι.rawMap_apply, isUnit_map_iff]

lemma IsLogChart.exists_affine_open_raw (w : ι → X.Raw)
    (h : IsLogChart f D x (fun i => w i x)) (hw : ∀ i, X.RegAt x (w i))
    (hc : (boundaryIdeal D).IsCartier) {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ (U : Set X) ⊆ s ∧
      (∀ i, X.RegOn U (w i)) ∧
      ∀ y ∈ U, IsLogChart f D y (fun i => w i y) := by
  obtain ⟨V, hV, hVo, hx⟩ := mem_nhds_iff.mp
    (((h.eventually w hw hc).and (eventually_all.mpr (fun i => (hw i).eventually))).and
     (eventually_mem_set.mpr hs))
  obtain ⟨U, hU, hxU, e⟩ := exists_isAffineOpen_mem_and_subset (U := ⟨V, hVo⟩) hx
  exact ⟨U, hU, hxU, fun _ hy => (hV (e hy)).2,
    fun i _ hy => (hV (e hy)).1.2 i,
    fun _ hy => (hV (e hy)).1.1⟩

lemma IsLogChart.exists_crossingChart (h : IsLogChart f D x z) (hD : IsClosed D)
    (hc : (boundaryIdeal D).IsCartier) :
    ∃ (U : X.Opens) (hx : x ∈ U) (a : U.toScheme ⟶ 𝔸(ι; S)),
      CrossingChart (U.ι ≫ f) (U.ι ⁻¹' D) a Set.univ ∧
      ∀ i, a.rawMap (raw S i) ⟨x, hx⟩ = (U.ι.mapOs ⟨x, hx⟩) (z i) := by
  choose w hw e using fun i => X.exists_regAt (z i)
  rw [← funext e] at h ⊢
  obtain ⟨U, _, hx, _, hw, hU⟩ := h.exists_affine_open_raw w hw hc univ_mem
  obtain ⟨a, ha, hm⟩ := exists_crossingChart_on hD U w hw hU
  exact ⟨U, hx, a, ha, fun i => congrFun (hm i) _⟩

end Charts

lemma SNC.zariskiLocallyCrossing [IsReduced S] (h : SNC f D) :
    ZariskiLocallyCrossing f D := by
  intro x
  obtain ⟨z, hz⟩ := h.exists_logChart x rfl
  obtain ⟨U, hx, a, ha, _⟩ := hz.exists_crossingChart h.isClosed h.isCartier
  exact ⟨U, hx, _, a, _, ha⟩

lemma EtaleLocallyCrossing.nc (h : EtaleLocallyCrossing f D) : NC f D := by
  intro x
  obtain ⟨_, _, hp, hx, _, _, _, ha⟩ := h x
  exact ⟨_, _, hp, hx, ha.snc⟩

lemma ZariskiLocallyCrossing.etale (h : ZariskiLocallyCrossing f D) :
    EtaleLocallyCrossing f D := by
  intro x
  obtain ⟨U, hx, ha⟩ := h x
  exact ⟨_, U.ι, inferInstance, ⟨⟨x, hx⟩, rfl⟩, ha⟩

theorem nc_iff_etaleLocallyCrossing [IsReduced S] :
    NC f D ↔ EtaleLocallyCrossing f D := by
  refine ⟨?_, EtaleLocallyCrossing.nc⟩
  intro h x
  obtain ⟨_, p, _, ⟨y, rfl⟩, hs⟩ := h x
  obtain ⟨U, hy, ha⟩ := hs.zariskiLocallyCrossing y
  refine ⟨_, U.ι ≫ p, inferInstance, ⟨⟨y, hy⟩, rfl⟩, ?_⟩
  rw [Category.assoc]
  exact ha

end OAI.NumberTheory.Vojta.Geometry

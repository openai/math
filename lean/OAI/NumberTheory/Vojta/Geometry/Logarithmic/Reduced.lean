module

public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.SimpleCrossings
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Boundary
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed
import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension
import OAI.NumberTheory.Transcendence.Geo.Ideal.Decompose
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced

/-!
# Reduced structure on SNC boundaries

Over a reduced base, the reduced structure on a relative SNC boundary
has ideal the product of the label ideals. In particular it's Cartier,
and the formula persists on pullback as long as the pullback is SNC with
the same labels, again over a reduced base.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped nonZeroDivisors

namespace OAI.NumberTheory.Vojta.Geometry

open Scheme.IdealSheafData

variable {X Y S T : Scheme.{0}}

lemma mul_eq_inf {I J : X.IdealSheafData} (hI : I.IsCartier)
    (h : (I.comap J.subschemeι).IsCartier) :
    I * J = I ⊓ J := by
  apply ext_stalk
  intro x
  rw [stalk_mul, stalk_inf]
  by_cases hx : x ∈ J.support
  · obtain ⟨y, rfl⟩ := J.range_subschemeι.ge hx
    obtain ⟨a, _, ha⟩ := hI.exists_stalk (J.subschemeι y)
    let φ := J.subschemeι.mapOs y
    have hφ : φ a ∈ (J.subscheme.Os y)⁰ := by
      apply (h.principal y).of_le_span
      rw [stalk_comap, ha, Ideal.map_span, Set.image_singleton]
    rw [ha, ← ker_mapOs_subschemeι]
    refine le_antisymm Ideal.mul_le_inf ?_
    rintro b ⟨hb, hb'⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
    refine Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (show φ c = 0 from ?_)
    rw [← mul_cancel_left_mem_nonZeroDivisors hφ, mul_zero, ← map_mul]
    exact hb'
  · rw [mem_support_iff_stalk_ne_top, not_ne_iff] at hx
    rw [hx, Ideal.mul_top, inf_top_eq]

variable {f : X ⟶ S} {D : Set X} {ι : Type} {I : ι → X.IdealSheafData}

lemma le_prod_labels (hs : f.SNC I) {J : X.IdealSheafData} (s : Finset ι) :
    J ≤ ∏ i ∈ s, I i ↔ ∀ i ∈ s, J ≤ I i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, show (1 : X.IdealSheafData) = ⊤ from rfl]
    simp
  | @insert j s hj ih =>
    have m := mul_eq_inf (isCartier_prod (s := s) fun i _ => hs.isCartier i) (J := I j)
      (by
        rw [comap_prod]
        refine isCartier_prod fun i hi => ?_
        exact (hs.stratum_one j (ker_subschemeι _)).isCartier
          ⟨i, fun h => hj (h ▸ hi)⟩)
    rw [Finset.prod_insert hj, mul_comm, m, le_inf_iff, ih, and_comm]
    simp

lemma boundaryIdeal_eq_prod [Fintype ι] [IsReduced S] (hs : f.SNC I)
    (hD : ∀ x, x ∈ D ↔ ∃ i, x ∈ (I i).support) :
    boundaryIdeal D = ∏ i, I i := by
  apply le_antisymm
  · rw [le_prod_labels hs]
    intro i _
    have := (hs.stratum_one i (ker_subschemeι _)).smooth
    have := Smooth.isReduced ((I i).subschemeι ≫ f)
    rw [le_iff_support]
    change ((I i).support : Set X) ⊆ _
    rw [coe_support_boundaryIdeal]
    exact fun x hx => subset_closure ((hD x).mpr ⟨i, hx⟩)
  · rw [le_boundaryIdeal_iff]
    intro x hx
    obtain ⟨i, hi⟩ := (hD x).mp hx
    exact mem_support_prod.mpr ⟨i, Finset.mem_univ _, hi⟩

lemma SNC.isCartier [IsReduced S] (h : SNC f D) : (boundaryIdeal D).IsCartier := by
  obtain ⟨ι, I, hs, hD⟩ := h
  have := hs.finite
  let := Fintype.ofFinite ι
  rw [boundaryIdeal_eq_prod hs hD]
  exact isCartier_prod fun i _ => hs.isCartier i

variable {p : Y ⟶ X} {q : T ⟶ S} {g : Y ⟶ T}

lemma boundaryIdeal_preimage [IsReduced S] [IsReduced T] (hs : f.SNC I)
    (hD : ∀ x, x ∈ D ↔ ∃ i, x ∈ (I i).support)
    (ht : g.SNC fun i => (I i).comap p) :
    boundaryIdeal (p ⁻¹' D) = (boundaryIdeal D).comap p := by
  have := hs.finite
  let := Fintype.ofFinite ι
  rw [boundaryIdeal_eq_prod ht (supports_comap hD p), boundaryIdeal_eq_prod hs hD, comap_prod]

namespace SNC

variable [IsReduced S]

lemma boundaryIdeal_baseChange [IsReduced T] (sq : IsPullback p g f q) (h : SNC f D) :
    boundaryIdeal (p ⁻¹' D) = (boundaryIdeal D).comap p := by
  obtain ⟨_, _, hs, hD⟩ := h
  exact boundaryIdeal_preimage hs hD (hs.baseChange sq)

lemma boundaryLine_baseChange [IsReduced T] (sq : IsPullback p g f q) (h : SNC f D) :
    (boundaryLine (p ⁻¹' D)).Isomorphic (p.lineMap (boundaryLine D)) :=
  boundaryLine_comap_of_eq p h.isCartier (h.baseChange sq).isCartier
    (h.boundaryIdeal_baseChange sq)

omit [IsReduced S] in
lemma boundaryIdeal_comp {g : S ⟶ T} {E : Set S} [IsReduced T]
    (h : SNC f D) (h' : SNC g E) :
    boundaryIdeal (D ∪ f ⁻¹' E) = boundaryIdeal D * (boundaryIdeal E).comap f := by
  obtain ⟨ι, I, hs, hD⟩ := h
  obtain ⟨κ, J, ht, hE⟩ := h'
  have := hs.finite
  have := ht.finite
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  have := ht.smooth
  have := Smooth.isReduced g
  rw [boundaryIdeal_eq_prod (hs.comp ht) (by
    intro x; rw [Set.mem_union, hD, supports_comap hE, Sum.exists, or_comm]; rfl),
    boundaryIdeal_eq_prod hs hD, boundaryIdeal_eq_prod ht hE, comap_prod,
    Fintype.prod_sum_type, mul_comm]
  rfl

omit [IsReduced S] in
lemma boundaryLine_comp {g : S ⟶ T} {E : Set S} [IsReduced T]
    (h : SNC f D) (h' : SNC g E) :
    (boundaryLine (D ∪ f ⁻¹' E)).Isomorphic
      (boundaryLine D * f.lineMap (boundaryLine E)) := by
  have := h'.smooth
  have := Smooth.isReduced g
  have hs := (cuts_boundary h.isCartier).mul ((cuts_boundary h'.isCartier).comap f)
  rw [← h.boundaryIdeal_comp h'] at hs
  exact (cuts_boundary (h.comp h').isCartier).isomorphic hs (h.comp h').isCartier

end SNC

lemma reduced_boundaryIdeal (D : Set X) : IsReduced (boundaryIdeal D).subscheme := by
  unfold boundaryIdeal
  infer_instance

open CategoryTheory.Limits TopologicalSpace

lemma boundaryIdeal_comap (D : Set X) (p : Y ⟶ X) [Smooth p] :
    boundaryIdeal (p ⁻¹' D) = (boundaryIdeal D).comap p := by
  have := reduced_boundaryIdeal D
  have := Smooth.isReduced (((boundaryIdeal D).comapIso p).hom ≫ pullback.snd _ _)
  have e : ((boundaryIdeal D).comap p).support = ⟨closure (p ⁻¹' D), isClosed_closure⟩ := by
    ext y
    rw [support_comap]
    change y ∈ p ⁻¹' closure D ↔ y ∈ closure (p ⁻¹' D)
    rw [p.isOpenMap.preimage_closure_eq_closure_preimage p.continuous]
  rw [boundaryIdeal, ← e, vanishingIdeal_support_of_reduced]

lemma isCartier_boundaryIdeal_comap (p : Y ⟶ X) [Smooth p]
    (h : (boundaryIdeal D).IsCartier) : (boundaryIdeal (p ⁻¹' D)).IsCartier := by
  rw [boundaryIdeal_comap]
  exact h.comap p

lemma boundaryLine_comap (p : Y ⟶ X) [Smooth p] (h : (boundaryIdeal D).IsCartier) :
    (boundaryLine (p ⁻¹' D)).Isomorphic (p.lineMap (boundaryLine D)) :=
  boundaryLine_comap_of_eq p h (isCartier_boundaryIdeal_comap p h) (boundaryIdeal_comap D p)

open IsLocalRing

lemma principalCartier_of_faithfullyFlat {R R' : Type} [CommRing R] [CommRing R'] [IsLocalRing R']
    {J : Ideal R} (φ : R →+* R') (hf : φ.FaithfullyFlat) (hp : PrincipalCartier (J.map φ)) :
    PrincipalCartier J := by
  obtain ⟨b, hb, e⟩ := hp
  have : ¬ J.map φ ≤ Ideal.span {b} * maximalIdeal R' := by
    rw [e, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton_mul]
    rintro ⟨u, hu, he⟩
    exact (show ¬ IsUnit u from hu) (by
      rw [(mul_cancel_left_mem_nonZeroDivisors hb).mp (he.trans (mul_one b).symm)]
      exact isUnit_one)
  rw [Ideal.map_le_iff_le_comap] at this
  obtain ⟨a, ha, ha'⟩ := Set.not_subset.mp this
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (e.le (Ideal.mem_map_of_mem φ ha))
  have hv : IsUnit u := by
    by_contra h
    exact ha' (Ideal.mem_span_singleton_mul.mpr ⟨u, h, hu.symm⟩)
  refine ⟨a, mem_nonZeroDivisors_of_injective hf.injective
    (hu.symm ▸ mul_mem hb hv.mem_nonZeroDivisors), ?_⟩
  let := φ.toAlgebra
  have : Module.FaithfullyFlat R R' := hf
  apply Ideal.map_injective_of_faithfullyFlat (B := R')
  rw [Ideal.map_span, Set.image_singleton]
  change J.map φ = Ideal.span {φ a}
  rw [e, hu, Ideal.span_singleton_mul_right_unit hv]

lemma ideal_map_injective (p : Y ⟶ X) [Flat p] (y : Y) :
    Function.Injective (Ideal.map (p.mapOs y)) :=
  letI := (p.mapOs y).toAlgebra
  have : Module.FaithfullyFlat (X.Os (p y)) (Y.Os y) := p.faithfullyFlat_mapOs y
  Ideal.map_injective_of_faithfullyFlat

open Filter Topology

lemma isCartier_of_etaleLocal {J : X.IdealSheafData}
    (h : ∀ x : X, ∃ (Y : Scheme.{0}) (p : Y ⟶ X), Etale p ∧
      x ∈ Set.range p ∧ (J.comap p).IsCartier) : J.IsCartier := by
  refine isCartier_of_exists_span fun x => ?_
  obtain ⟨Y, p, _, ⟨y, rfl⟩, hc⟩ := h x
  have hp (z : Y) : PrincipalCartier (J.stalk (p z)) :=
    principalCartier_of_faithfullyFlat _ (p.faithfullyFlat_mapOs z) (by
      rw [← stalk_comap]
      exact hc.principal z)
  obtain ⟨a, _, ha⟩ := hp y
  obtain ⟨s, hs, rfl⟩ := X.exists_regAt a
  refine ⟨s, hs, ?_⟩
  rw [← p.isOpenMap.map_nhds_eq p.continuous.continuousAt, eventually_map]
  refine ((hc.fg.fgAt y).eventually_eq ((fgAt_span_singleton hs).comap p y)
    (by rw [stalk_comap, ha])).mono fun z hz => ?_
  rw [stalk_comap] at hz
  have e := ideal_map_injective p z hz
  exact ⟨e, (hp z).of_le_span e.le⟩

namespace NC

variable [IsReduced S]

lemma isCartier (h : NC f D) : (boundaryIdeal D).IsCartier := by
  refine isCartier_of_etaleLocal fun x => ?_
  obtain ⟨Y, p, _, hx, hs⟩ := h x
  refine ⟨Y, p, inferInstance, hx, ?_⟩
  rw [← boundaryIdeal_comap]
  exact hs.isCartier

lemma boundaryIdeal_baseChange [IsReduced T] (sq : IsPullback p g f q) (h : NC f D) :
    boundaryIdeal (p ⁻¹' D) = (boundaryIdeal D).comap p := by
  apply ext_stalk
  intro y
  obtain ⟨U, i, _, ⟨u, e⟩, hs⟩ := h (p y)
  obtain ⟨z, _, rfl⟩ := Scheme.Pullback.exists_preimage_pullback u y e
  have sq' := (IsPullback.of_hasPullback i p).paste_vert sq
  apply ideal_map_injective (pullback.snd i p) z
  rw [← stalk_comap, ← stalk_comap, ← boundaryIdeal_comap,
    ← comap_comp, ← pullback.condition, comap_comp, ← boundaryIdeal_comap,
    ← hs.boundaryIdeal_baseChange sq']
  have e' : pullback.snd i p ⁻¹' (p ⁻¹' D) = pullback.fst i p ⁻¹' (i ⁻¹' D) := by
    change (pullback.snd i p ≫ p) ⁻¹' D = _
    rw [← pullback.condition]
    rfl
  rw [e']

lemma boundaryLine_baseChange [IsReduced T] (sq : IsPullback p g f q) (h : NC f D) :
    (boundaryLine (p ⁻¹' D)).Isomorphic (p.lineMap (boundaryLine D)) :=
  boundaryLine_comap_of_eq p h.isCartier (h.baseChange sq).isCartier
    (h.boundaryIdeal_baseChange sq)

end NC

end OAI.NumberTheory.Vojta.Geometry

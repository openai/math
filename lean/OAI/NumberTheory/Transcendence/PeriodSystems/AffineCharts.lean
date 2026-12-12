module

public import OAI.NumberTheory.Transcendence.PeriodSystems.MarkedBase
public import OAI.NumberTheory.Transcendence.Geo.An.Eval
public import OAI.NumberTheory.Transcendence.Lefschetz.TopCart
import OAI.NumberTheory.Transcendence.Curves.SolMaps

/-!
# Affine charts on a marked base

Affine probes that are open immersions after base change give charts around
every point. The space of lifted points is a topological pullback. For a chart,
projection to the universal cover is an open embedding, and localization
restricts the chart to a principal open.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodSystems

open AlgebraicGeometry CategoryTheory Set Topology

variable {W : MarkedBase} {K L : IntermediateField ℚ ℂ}

abbrev complexPoint (K : IntermediateField ℚ ℂ) := Sp.pt (algebraMap K ℂ)

theorem complexPoint_fieldInclusion (h : K ≤ L) : (Sp.map (fieldInclusion h)).pt (complexPoint L) = complexPoint K := by
  rw [complexPoint, Sp.map_pt, Sp.toRingHom_pt]
  rfl

namespace MarkedBase

variable (W) (h : W.field ≤ K)

abbrev cart := W.model.cart (Sp.map (fieldInclusion h))

theorem smooth_baseChange : Smooth (W.baseChange h).π :=
  MorphismProperty.of_isPullback (W.cart h).pb W.smooth

theorem geometricallyConnected_baseChange : GeometricallyConnected (W.baseChange h).π :=
  MorphismProperty.of_isPullback (W.cart h).pb W.geometricallyConnected

theorem isIso_cart_self : IsIso (W.cart le_rfl).hom := by
  have : IsIso (Sp.map (fieldInclusion (le_rfl : W.field ≤ W.field))) := by
    change IsIso (Sp.map (RingHom.id W.field))
    rw [Sp.map_id]
    infer_instance
  exact (W.cart le_rfl).pb.isIso_fst_of_isIso

def baseChangeHomeomorph : (W.baseChange h).pt (complexPoint K) ≃ₜ W.model.pt (complexPoint W.field) :=
  (W.cart h).pb.anHomeomorph (complexPoint_fieldInclusion h)

def baseChangeCoveringPoint : W.Cover → (W.baseChange h).pt (complexPoint K) :=
  (W.baseChangeHomeomorph h).symm ∘ W.coveringPoint

theorem isCoveringMap_baseChangeCoveringPoint : IsCoveringMap (W.baseChangeCoveringPoint h) :=
  W.covering.homeomorph_comp _

theorem surjective_baseChangeCoveringPoint : Function.Surjective (W.baseChangeCoveringPoint h) :=
  (W.baseChangeHomeomorph h).symm.surjective.comp W.surj

end MarkedBase

namespace AffineProbe
variable (P : AffineProbe W K)

theorem chart_cart : P.chart ≫ (W.cart P.le).hom = P.f :=
  (W.cart P.le).pb.lift_fst ..

theorem chart_over : P.chart ≫ (W.baseChange P.le).π = Sp.map (algebraMap K P.A) :=
  (W.cart P.le).pb.lift_snd ..

theorem IsChart.immersion {P : AffineProbe W K} (hP : P.IsChart) :
    IsOpenImmersion P.chart := hP

theorem isChart_iff (P : AffineProbe W W.field) : P.IsChart ↔ IsOpenImmersion P.f := by
  have := W.isIso_cart_self
  rw [IsChart, ← P.chart_cart]
  exact ⟨fun _ => by infer_instance, fun _ => .of_comp _ (W.cart P.le).hom⟩

theorem Hom.chart {P Q : AffineProbe W K} (η : P.Hom Q) :
    Sp.map η.r ≫ Q.chart = P.chart := by
  apply (W.cart P.le).pb.hom_ext
  · rw [Category.assoc, Q.chart_cart, P.chart_cart, η.over]
  · rw [Category.assoc, Q.chart_over, P.chart_over, ← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext η.comm)

theorem IsChart.away {P : AffineProbe W K} (hP : P.IsChart) (a : P.A) :
    (P.away a).IsChart := by
  have : IsOpenImmersion (Sp.map (P.awayMap a).r) :=
    .of_isLocalization (S := Localization.Away a) a
  have := hP.immersion
  rw [IsChart, ← (P.awayMap a).chart]
  infer_instance

/-- Chart on points. -/
def chartPoint : P.Points → (W.baseChange P.le).pt (complexPoint K) :=
  P.chart.an P.chart_over ∘ Sol.ptHomeo _ _

theorem continuous_chartPoint : Continuous P.chartPoint :=
  (P.chart.continuous_an P.chart_over).comp (Sol.ptHomeo _ _).continuous

theorem baseChangeCoveringPoint_eq_chartPoint_iff (t : W.Cover) (x : P.Points) :
    W.baseChangeCoveringPoint P.le t = P.chartPoint x ↔ (W.coveringPoint t).val = P.f.pt x.pt := by
  rw [MarkedBase.baseChangeCoveringPoint, Function.comp_apply, Homeomorph.symm_apply_eq, Subtype.ext_iff]
  change _ = (W.cart P.le).hom.pt (P.chart.pt _) ↔ _
  rw [← Scheme.pt.pt_comp, P.chart_cart, Sol.ptHomeo_apply_val]

theorem baseChangeCoveringPoint_lift (v : P.LiftedPoint) :
    W.baseChangeCoveringPoint P.le (P.lift v) = P.chartPoint (P.point v) :=
  (P.baseChangeCoveringPoint_eq_chartPoint_iff _ _).mpr (P.coveringPoint v)

theorem topCart : TopCart P.point P.lift P.chartPoint (W.baseChangeCoveringPoint P.le) where
  comm v := (P.baseChangeCoveringPoint_lift v).symm
  isEmbedding := .subtypeVal
  lift y z h := ⟨⟨(y,z), (P.baseChangeCoveringPoint_eq_chartPoint_iff _ _).mp h.symm⟩, rfl, rfl⟩
  continuous_j := P.continuous_chartPoint
  continuous_q := (W.isCoveringMap_baseChangeCoveringPoint _).continuous

theorem isLocalHomeomorph_point : IsLocalHomeomorph P.point :=
  P.topCart.isLocalHomeomorph_f (W.isCoveringMap_baseChangeCoveringPoint _).isLocalHomeomorph

theorem surjective_point : Function.Surjective P.point :=
  P.topCart.surjective_f (W.surjective_baseChangeCoveringPoint _)

theorem surjective_eval : Function.Surjective P.eval :=
  Sol.equivAlgHom.surjective.comp P.surjective_point

namespace IsChart

variable {P} (hP : P.IsChart)
include hP

theorem isOpenEmbedding_chartPoint : IsOpenEmbedding P.chartPoint :=
  have := hP.immersion
  (P.chart.isOpenEmbedding_an P.chart_over).comp (Sol.ptHomeo _ _).isOpenEmbedding

theorem isOpenEmbedding_lift : IsOpenEmbedding P.lift :=
  P.topCart.flip.isOpenEmbedding_f hP.isOpenEmbedding_chartPoint

theorem mem_range_lift (t : W.Cover) :
    t ∈ range P.lift ↔ (W.baseChangeCoveringPoint P.le t).val.support ∈ range P.chart := by
  have := hP.immersion
  rw [P.topCart.flip.range_f, chartPoint, (Sol.ptHomeo _ _).surjective.range_comp,
    Scheme.Hom.range_an_support]
  rfl

end IsChart
end AffineProbe

namespace AffineProbe

variable (P : AffineProbe W K)

theorem Hom.image {P : AffineProbe W K} {Q : AffineProbe W L} (η : P.Hom Q) (x : P.Points) :
    Q.f.pt (η.mapPoint x).pt = P.f.pt x.pt := by
  rw [← η.over, Scheme.pt.pt_comp, Sp.map_pt, Sol.toRingHom_pt]
  rfl

theorem Hom.topCart {P : AffineProbe W K} {Q : AffineProbe W L} (η : P.Hom Q) :
    TopCart η.map P.point Q.point η.mapPoint := by
  refine TopCart.mk' (fun _ => rfl) η.continuous P.continuous_point Q.continuous_point
    η.continuous_mapPoint ?_ ?_ ?_
  · intro v l h k
    exact P.topCart.le_nhds k ((Q.continuous_lift.tendsto _).comp h)
  · intro v w h k
    exact P.topCart.ext k (congrArg Q.lift h)
  · intro w x h
    obtain ⟨v,xv,tv⟩ := P.topCart.lift x (Q.lift w) ((P.baseChangeCoveringPoint_eq_chartPoint_iff _ _).mpr (by
      rw [Q.coveringPoint, h, η.image])).symm
    exact ⟨v, Q.topCart.ext ((congrArg η.mapPoint xv).trans h.symm) tv, xv⟩

theorem isOpenEmbedding_away (a : P.A) : IsOpenEmbedding (P.awayMap a).map :=
  (P.awayMap a).topCart.isOpenEmbedding_f
    (Sol.isOpenEmbedding_restrict_away (Localization.Away a) a)

theorem mem_range_away (a : P.A) (v : P.LiftedPoint) :
    v ∈ range (P.awayMap a).map ↔ P.eval v a ≠ 0 := by
  have e := Sol.range_restrict_away (B := Localization.Away a) (ι := algebraMap K ℂ) a
  change range (P.awayMap a).mapPoint = _ at e
  rw [(P.awayMap a).topCart.range_f, e, mem_preimage, mem_ofPred, isUnit_iff_ne_zero]
  rfl

end AffineProbe

namespace MarkedBase

variable (W) (h : W.field ≤ K) (h' : K ≤ qbar)

section

variable {A : Type} [CommRing A] [Algebra K A] (i : Sp A ⟶ (W.baseChange h).X) [IsOpenImmersion i]
  (w : i ≫ (W.baseChange h).π = Sp.map (algebraMap K A))

/-- Any affine open is represented. -/
abbrev ofOpen : AffineProbe W K where
  le := h
  field_le_qbar := h'
  A := A
  f := i ≫ (W.cart h).hom
  over := by rw [Category.assoc, (W.cart h).pb.w, ← Category.assoc, w]
  smooth := by
    have := W.smooth_baseChange h
    have : Smooth (Sp.map (algebraMap K A)) := by rw [← w]; infer_instance
    exact RingHom.smooth_algebraMap.mp (HasRingHomProperty.Spec_iff.mp this)

theorem chart_ofOpen : (W.ofOpen h h' i w).chart = i := by
  apply (W.cart h).pb.hom_ext
  · exact (W.ofOpen h h' i w).chart_cart
  · rw [AffineProbe.chart_over, w]

theorem isChart_ofOpen : (W.ofOpen h h' i w).IsChart := by
  rw [AffineProbe.IsChart, chart_ofOpen]
  infer_instance

end

include h'

theorem exists_chart_of_point (x : (W.baseChange h).X) :
    ∃ P : AffineProbe W K, P.IsChart ∧ x ∈ range P.chart := by
  obtain ⟨A,_,i,_,hx⟩ :
      ∃ (A : Type) (_ : CommRing A) (i : Sp A ⟶ (W.baseChange h).X),
        IsOpenImmersion i ∧ x ∈ range i :=
    let c := (W.baseChange h).X.affineCover
    ⟨_,_, c.f (c.idx x), inferInstanceAs (IsOpenImmersion (c.f _)), c.covers x⟩
  let := (Sp.pre (i ≫ (W.baseChange h).π)).toAlgebra
  have w : i ≫ (W.baseChange h).π = Sp.map (algebraMap K A) := (Sp.map_pre _).symm
  exact ⟨_, W.isChart_ofOpen h h' i w, by rwa [chart_ofOpen]⟩

include h

theorem exists_chart (t : W.Cover) :
    ∃ P : AffineProbe W K, P.IsChart ∧ ∃ v, P.lift v = t := by
  obtain ⟨P,hP,ht⟩ := W.exists_chart_of_point h h' (W.baseChangeCoveringPoint h t).val.support
  exact ⟨P,hP,(hP.mem_range_lift _).mpr ht⟩

omit h h'

theorem exists_chart_of_model_point (x : W.model.X) :
    ∃ P : AffineProbe W W.field, P.IsChart ∧ x ∈ range P.f := by
  have := W.isIso_cart_self
  obtain ⟨y,rfl⟩ := Scheme.Hom.surjective (W.cart le_rfl).hom x
  obtain ⟨P,hP,z,rfl⟩ := W.exists_chart_of_point le_rfl W.field_le_qbar y
  exact ⟨P,hP,z, by rw [← P.chart_cart, Scheme.Hom.comp_apply]⟩

end MarkedBase

namespace AffineProbe

/-! ## Compatibility with an affine cover of the base

This supports using pullback data on all probes to present data on
the base itself: work on an affine cover of W. Compatibility on
overlaps amounts to compatibility on further affine opens. And any
probe locally maps into an affine of this cover.
-/

theorem over_base (Q : AffineProbe W W.field) :
    Q.f ≫ W.model.π = Sp.map (algebraMap W.field Q.A) := by
  rw [Q.over]
  change _ ≫ Sp.map (RingHom.id W.field) = _
  rw [Sp.map_id, Category.comp_id]

variable {P : AffineProbe W K} {Q : AffineProbe W W.field}

/-- Lift into a probe over W.field via a factorization of `P.f`. -/
def ofMap (g : Sp P.A ⟶ Sp Q.A) (h : g ≫ Q.f = P.f) : P.Hom Q where
  le := P.le
  r := Sp.pre g
  comm a := by
    have : (Sp.pre g).comp (algebraMap W.field Q.A) =
        (algebraMap K P.A).comp (fieldInclusion P.le) := by
      rw [← Sp.pre_map ((Sp.pre g).comp _), Sp.map_comp, Sp.map_pre, ← Q.over_base,
        ← Category.assoc, h, P.over, ← Sp.map_comp, Sp.pre_map]
    exact DFunLike.congr_fun this a
  over := by rw [Sp.map_pre, h]

theorem IsChart.exists_hom_iff (hQ : Q.IsChart) :
    Nonempty (P.Hom Q) ↔ range P.f ⊆ range Q.f := by
  have := Q.isChart_iff.mp hQ
  constructor
  · rintro ⟨η⟩ _ ⟨x,rfl⟩
    refine ⟨(Sp.map η.r) x, ?_⟩
    rw [← Scheme.Hom.comp_apply, η.over]
  · exact fun h => ⟨ofMap _ (IsOpenImmersion.lift_fac _ _ h)⟩

theorem Hom.ext {Q : AffineProbe W L} {η η' : P.Hom Q} (h : η.r = η'.r) : η = η' := by
  cases η; cases η'; cases h; rfl

theorem IsChart.hom_ext (hQ : Q.IsChart) (η η' : P.Hom Q) : η = η' := by
  have := Q.isChart_iff.mp hQ
  have h : Sp.map η.r = Sp.map η'.r := by rw [← cancel_mono Q.f, η.over, η'.over]
  exact Hom.ext (by rw [← Sp.pre_map η.r, h, Sp.pre_map])

theorem range_awayMap (P : AffineProbe W K) (a : P.A) :
    range (Sp.map (P.awayMap a).r) =
      (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum P.A)) :=
  PrimeSpectrum.localization_away_comap_range (Localization.Away a) a

theorem IsChart.exists_away_hom (hQ : Q.IsChart)
    (x : PrimeSpectrum P.A) (hx : P.f x ∈ range Q.f) :
    ∃ a ∉ x.asIdeal, Nonempty ((P.away a).Hom Q) := by
  have := Q.isChart_iff.mp hQ
  obtain ⟨-, ⟨a,rfl⟩, xa, sub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open (a := x)
      (u := P.f ⁻¹' range Q.f) hx (Q.f.isOpenEmbedding.isOpen_range.preimage P.f.continuous)
  refine ⟨a, xa, hQ.exists_hom_iff.mpr ?_⟩
  rw [← (P.awayMap a).over]
  rintro _ ⟨y,rfl⟩
  rw [Scheme.Hom.comp_apply]
  exact sub ((P.range_awayMap a).subset ⟨y,rfl⟩)

end AffineProbe

end OAI.NumberTheory.Transcendence.PeriodSystems

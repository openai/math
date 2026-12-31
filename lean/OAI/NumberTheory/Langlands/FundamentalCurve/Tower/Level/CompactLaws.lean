module

public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.CompactPrinciple
import OAI.Topology.Langlands.Separate

/-!
# Compact laws from calibration and compact principle
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open MeasureTheory.Langlands Topology.Langlands

open ArithmeticIntersections Arith _root_.Topology _root_.MeasureTheory WireSys.SubRightAct

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)

/-- Descending continuity from evals. -/
theorem continuous_of_compactPt [Nonempty L.CompactPt] {Y : Type*} [TopologicalSpace Y]
    (ho : ∀ v, IsOpen (Set.range (L.compactPt v)))
    (hc : ∀ v, Continuous (L.compactPt v))
    (hs : ∀ x, ∃ v, x ∈ Set.range (L.compactPt v))
    (f : L.CompactPt → Y)
    (hf : ∀ v, Continuous (f ∘ L.compactPt v)) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨v, hv⟩ := hs x
  have hq : IsQuotientMap (Set.rangeFactorization (L.compactPt v)) := by
    have hm : Continuous (Set.rangeFactorization (L.compactPt v)) := (hc v).subtype_mk _
    exact hm.isClosedMap.isQuotientMap hm Set.rangeFactorization_surjective
  have he : ContinuousOn f (Set.range (L.compactPt v)) :=
    continuousOn_iff_continuous_domRestrict.mpr (hq.continuous_iff.mpr (hf v))
  exact he.continuousAt ((ho v).mem_nhds hv)

variable [EvalPointKit B.R] [SlopeTensor B.R] [TotalOnKit B.R] [HavePointCore]

theorem compactLaws_of
    (h : ∀ v, L.D.Calibrated (B.compact v))
    (hc : CompactPrinciple B L.D)
    (hp : Pairwise (fun v w => (B.compact v).Coprime (B.compact w)))
    (hw : ∀ {x : L.Pt}, ¬ IsCompact (MulAction.orbit L.Z x) →
      ∀ z : L.Z, z • x = x → z = 1) : L.CompactLaws := by
  have hn (v) (e : (B.compact v).Eval) :
      ∃ x : L.CompactPt, x.point = L.tangent e :=
    ⟨⟨(h v).pt e, (h v).compact_orbit e⟩, rfl⟩
  have : Nonempty L.CompactPt := ⟨(hn none (Classical.ofNonempty)).choose⟩
  have he (v) (e : (B.compact v).Eval) :
      (L.compactPt v e).point = L.D.tan e := compactPt_spec (hn v e)
  have ha (x : L.CompactPt) : L.D.tan x.eval = x.point :=
    CompactPt.eval_spec <| (hc.exhaustive x.pt x.compact).imp fun _ H => H.imp fun _ => Eq.symm
  have he' (x : L.CompactPt) : L.compactPt x.label x.eval = x :=
    CompactPt.point_injective ((he ..).trans (ha x))
  have hl (x : L.CompactPt) {v} {e : (B.compact v).Eval} (hx : x.point = L.D.tan e) :
      x.label = v := by
    by_contra hd
    exact (h x.label).apart (hp (Ne.symm hd)) _ _ ((ha x).trans hx)
  have hs (x : L.CompactPt) (z : L.Z) : (z • x).label = x.label := by
    obtain ⟨b, hb⟩ := (h x.label).smul_pt z x.eval
    apply hl _ (e := b)
    exact ((congrArg (L.D.actPoint z) (ha x)).symm.trans (congrArg Pt.toPoint hb.symm))
  have hrep (x : L.CompactPt) {v} (hv : x.label = v) :
      ∃ e : (B.compact v).Eval, x.point = L.D.tan e := by
    subst v; exact ⟨_, (ha x).symm⟩
  have ht (x : L.CompactPt) {v} {e : (B.compact v).Eval} (hx : x.point = L.D.tan e) (X) (t) :
      x.trace X t = e.trace (L.D.realization.c X) t := by
    obtain rfl := hl x hx
    exact (h _).trace_eq ((ha x).trans hx) _ _
  have hf (v) : Continuous (L.compactPt v) := by
    apply CompactPt.isEmbedding_point.continuous_iff.mpr
    exact (h v).continuous_tan.congr (fun _ => (he ..).symm)
  have ho (x : L.Pt) : IsOpen (MulAction.orbit L.Z x) :=
    ((h none).orbit x).isOpen_range
  have hr (v) : IsOpen (Set.range (L.compactPt v)) := by
    refine isOpen_iff_forall_mem_open.mpr ?_
    rintro _ ⟨e, rfl⟩
    refine ⟨_, ?_, (ho (L.compactPt v e).pt).preimage CompactPt.continuous_pt,
      MulAction.mem_orbit_self _⟩
    rintro x ⟨z, hz⟩
    have hx : z • L.compactPt v e = x := CompactPt.pt_injective hz
    have hv : x.label = v := by rw [← hx, hs, hl _ (he ..)]
    obtain ⟨a, ha⟩ := hrep x hv
    exact ⟨a, CompactPt.point_injective ((he ..).trans ha.symm)⟩
  refine
    { open_ptOrbit := ho, wandering := hw, point_compactPt := he
      label_compactPt := fun v e => hl _ (he v e)
      continuous_compactPt := hf, compactPt_eval := he'
      tight := fun v => (h v).tight
      trace_compactPt := fun v e => ht _ (he v e)
      slope_zero := ?_, trace_translate := ?_, continuous_trace := ?_
      label_eq := ?_, times := ?_, map_compactLaw_smul := ?_ }
  · intro x y
    constructor
    · intro e
      obtain ⟨a, ha'⟩ := hrep x e
      obtain ⟨z, hz⟩ := hc.transitive y.label a y.eval
      rw [← ha', ha] at hz
      exact ⟨z, CompactPt.point_injective hz⟩
    · rintro ⟨z,rfl⟩; exact (hs x z).symm
  · intro x t
    rw [hc.period x.label x.eval, ha]
    exact exists_congr fun z => and_congr_left' (show (z • x).point = x.point ↔ _ from CompactPt.point_injective.eq_iff)
  · intro v z
    have op : IsOpen (Set.range (CompactPt.pt (L := L))) := by
      refine isOpen_iff_forall_mem_open.mpr ?_
      rintro _ ⟨x, rfl⟩
      refine ⟨_, ?_, ho x.pt, MulAction.mem_orbit_self _⟩
      rintro _ ⟨w,rfl⟩
      exact ⟨w • x, rfl⟩
    borelize L.D.Spec
    have em : MeasurableEmbedding (CompactPt.point (L := L)) :=
      (Pt.embedding.comp ⟨CompactPt.isEmbedding_pt, op⟩).measurableEmbedding
    apply em.map_injective
    rw [compactLaw_eq, mapOrZero_eq_map (hf v).measurable.aemeasurable,
      Measure.map_map (continuous_const_smul z).measurable (hf v).measurable,
      Measure.map_map em.measurable ((continuous_const_smul z).comp (hf v)).measurable,
      Measure.map_map em.measurable (hf v).measurable]
    change (B.compact v).law.map (fun e => L.D.actPoint z (L.compactPt v e).point) = _
    simpa only [Function.comp_def, he] using (h v).map_tan z
  · intro x z X t
    obtain ⟨b, hb⟩ := hrep _ (hs x z)
    rw [ht _ (ha x).symm, ht _ hb]
    exact (h _).trace_smul ((congrArg (L.D.actPoint z) (ha x)).trans hb) X t
  · intro X
    apply continuous_prod_real_mono (fun (x : L.CompactPt) => x.trace X) _
      (fun x => x.eval.continuous_trace_time _) (fun x => x.eval.trace_mono _)
    intro t
    refine L.continuous_of_compactPt hr hf (fun x => ⟨_, _, he' x⟩) _ ?_
    intro v
    exact (Place.Eval.continuous_trace _ _ _).congr fun e => (ht _ (he v e) X t).symm
  · intro x X
    rw [← ha x]; exact (L.D.tan_isTangent _ _ _).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

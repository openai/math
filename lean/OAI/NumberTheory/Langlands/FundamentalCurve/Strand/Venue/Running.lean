module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Playing
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Trace
public import OAI.Topology.Langlands.Separate

/-! Working packages after covariance. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue

open Topology.Langlands
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

variable {D : Venue L}

open Filter
open scoped _root_.Topology

lemma Plays.open_joint [Grid L] (P : D.Plays) {X : Type*} [TopologicalSpace X]
    {S : Set (L.Pt × X)}
    (h : ∀ V, Cell V → IsOpen (Prod.map (D.inlet V) id ⁻¹' S)) :
    IsOpen S := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨x,t⟩ hx
  obtain ⟨V,c,hxv⟩ := cell_cover x
  let i := Prod.map (D.inlet V) (@id X)
  have k : IsClosed (i '' (i ⁻¹' S)ᶜ) :=
    ((P.cont c).isProperMap.prodMap isProperMap_id).isClosedMap _
      (h V c).isClosed_compl
  have o : ((x,t) : L.Pt × X) ∈ (i '' (i ⁻¹' S)ᶜ)ᶜ := by
    rintro ⟨y,hy,e⟩
    exact hy (show i y ∈ S from e ▸ hx)
  filter_upwards [k.isOpen_compl.mem_nhds o,
    continuous_fst.continuousAt (c.isOpen.mem_nhds hxv)]
  rintro ⟨z,u⟩ hn (hz : z ∈ V)
  obtain ⟨e,rfl⟩ : z ∈ range (D.inlet V) := (P.onto c).symm ▸ subset_closure hz
  exact not_not.mp fun h => hn ⟨(e,u),h,rfl⟩

lemma Plays.joint [Grid L] (P : D.Plays)
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : L.Pt × X → Y}
    (h : ∀ V, Cell V → Continuous (f ∘ Prod.map (D.inlet V) id)) :
    Continuous f :=
  continuous_def.mpr fun _ o => P.open_joint fun V c => o.preimage (h V c)

lemma Reads.slope_read (P : D.Reads)
    {V} (c : Cell V) (e : (D.spot V).Eval) (X s) :
    D.slope (D.inlet V e) X s = e.slope ((realizer L).c X) s := by
  have h := funext (P.read c e X)
  change (D.eye _).trace _ = _ at h
  rw [slope,Place.Eval.slope,Place.Eval.slope,h]

lemma Reads.total_read (P : D.Reads)
    {V} (c : Cell V) (e : (D.spot V).Eval) (X) :
    D.total (D.inlet V e) X = e.loss ((realizer L).c X) := by
  have h := funext (P.read c e X)
  change (D.eye _).trace _ = _ at h
  unfold total Place.Eval.loss
  rw [h]

lemma trace_cont [Grid L] [SlopeKit B.R]
    (P : D.Plays) (h : D.Reads) (X) :
    Continuous fun z : L.Pt × ℝ => D.trace z.1 X z.2 := by
  apply P.joint
  intro V c
  change Continuous fun z : _ × ℝ => D.trace (D.inlet V z.1) X z.2
  simp_rw [h.read c]
  exact continuous_prod_real_mono (fun e : (D.spot V).Eval => e.trace ((realizer L).c X))
    (Place.Eval.continuous_trace _ _)
    (fun e => e.continuous_trace_time _) (fun e => e.trace_mono _)

lemma slope_lsc [Grid L] [SlopeKit B.R]
    (P : D.Plays) (h : D.Reads) (X) :
    LowerSemicontinuous fun z : L.Pt × ℝ => D.slope z.1 X z.2 := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro r
  apply P.open_joint
  intro V c
  change IsOpen {z : _ × ℝ | r < D.slope (D.inlet V z.1) X z.2}
  simp_rw [h.slope_read c]
  rw [isOpen_iff_mem_nhds]
  let Y := (realizer L).c X
  rintro ⟨e,t⟩ (he : r < e.slope Y t)
  obtain ⟨u,tu,hi⟩ := (eventually_mem_nhdsWithin.and
    ((e.slope_right _ _).tendsto.eventually (lt_mem_nhds he))).exists
  have l : ∀ᶠ y in 𝓝 e, r < y.slope Y u :=
    (SlopeKit.lowerSemicontinuous_slope _ _ _) e r hi
  filter_upwards [continuous_fst.continuousAt.eventually l,
    continuous_snd.continuousAt.eventually (gt_mem_nhds (show t < u from tu))] with z l k
  exact l.trans_le (z.1.slope_anti Y k.le)

structure Running (D : Venue L) : Prop extends D.Plays, D.Heights

lemma Plays.running [Grid L] [SlopeTensor B.R] [EvalPointKit B.R]
    (P : D.Plays) (h : D.Reads) : D.Running where
  toPlays := P
  toReads := h
  right x X s := continuousWithinAt_Ioi_iff_Ici.mp ((D.eye x).slope_right _ _)
  nonneg x _ _ := (D.eye x).slope_nonneg ..
  anti x _ := (D.eye x).slope_anti _
  integral x X s hs := by
    rw [intervalIntegral.integral_of_le hs]
    exact ((D.eye x).integral_slope ..).symm
  derivative x _ _ hs := hasDerivWithinAt_Ioi_iff_Ici.mp ((D.eye x).hasDeriv_trace _ hs)
  at_zero x X := (P.read_slope (P.chosen x) (D.eye x) X).symm.trans (by rw [P.sample])
  mul x X Y s := ((D.eye x).slope_iso ((fare_realizer L).tensor X Y).some.symm _).trans
    ((D.eye x).slope_tensor ..)
  slope_borel X := (slope_lsc P h X).measurable
  continuous_trace := trace_cont P h

structure Live (D : Venue L) : Prop extends D.Running, D.Playing

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue

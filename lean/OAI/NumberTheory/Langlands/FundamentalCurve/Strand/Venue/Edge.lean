module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Running
public import OAI.NumberTheory.Langlands.TraceProbe
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionPart

/-! Continuity at both ends of the timeline. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

variable {D : Venue L}

open WireSys.SubRightAct Filter
open scoped _root_.Topology

lemma norm_zero (D : Venue L) (x X) : D.normalized x X 0 = x X := by simp [normalized]
lemma norm_infinity (D : Venue L) (x X) : D.normalized x X ∞ = L.H.rk X :=
  ite_eq_left rfl

lemma norm_interior (D : Venue L) (x X) {s} (hs : s ∈ Ioo 0 (∞ : ℝ≥0∞)) :
    D.normalized x X s = D.trace x X s.toReal / s.toReal := by
  rw [normalized,ite_eq_right hs.2.ne,ite_eq_right hs.1.ne']

lemma norm_ofReal (D : Venue L) (x X) {t} (ht : 0 < t) :
    D.normalized x X (ENNReal.ofReal t) = D.trace x X t / t := by
  rw [D.norm_interior _ _ ⟨ENNReal.ofReal_pos.mpr ht, ENNReal.ofReal_lt_top⟩,
    ENNReal.toReal_ofReal ht.le]

lemma norm_ng (D : Venue L) (x : L.Pt) (X t) :
    D.normalizedFull x.toPoint X t = D.normalized x X t := dite_eq_left x.ng

variable [SlopeKit B.R]

lemma anti_ratio (D : Venue L) (x X) {s t} (hs : 0 < s) (hst : s ≤ t) :
    D.trace x X t / t ≤ D.trace x X s / s := by
  rw [div_le_div_iff₀ (hs.trans_le hst) hs,trace,trace]
  let Y := (realizer L).c X
  linarith only [
    mul_le_mul_of_nonneg_right ((D.eye x).trace_sub_bounds Y hs.le hst).2 hs.le,
    mul_le_mul_of_nonneg_right ((D.eye x).trace_bounds Y hs.le).1 (sub_nonneg.mpr hst)]

variable (P : D.Running)
include P

lemma Running.bounds (x X s) :
    D.normalized x X s ∈ Icc (L.H.rk X) (x X) := by
  have r := x.toPoint.rk_le X
  rcases eq_or_ne s 0 with e|e
  · rw [e,D.norm_zero]; exact ⟨r,le_rfl⟩
  rcases eq_or_ne s ∞ with k|k
  · rw [k,D.norm_infinity]; exact ⟨le_rfl,r⟩
  rw [D.norm_interior _ _ ⟨pos_iff_ne_zero.mpr e,lt_top_iff_ne_top.mpr k⟩]
  have t := ENNReal.toReal_pos e k
  constructor
  · exact (one_mul _).symm.trans_le
      ((traceProbe (D.eye x) (realizer L).toMap t).rk_le X)
  · rw [← P.at_zero x X, div_le_iff₀ t]
    exact ((D.eye x).trace_bounds _ t.le).2

variable [HaveSpectrum] [B.Valid] [T.Valid] [TotalOnKit B.R]

omit [SlopeKit B.R] in
private lemma short (x : L.Pt) (X) [IsTorsion X] {ε : ℝ} (he : 0 < ε) :
    ∃ t > 0, D.trace x X t / t < ε := by
  have : IsTorsion ((realizer L).c X) :=
    B.R.rk_eq_zero.mp (((fare_realizer L).rk _).trans (IsTorsion.rk_eq _))
  have c := P.chosen x
  obtain ⟨U,hU,o,i⟩ := mem_nhds_iff.mp (L.structured.small X (ε/2) (half_pos he))
  have d := Measure.dense_of_ae ((D.spot (D.base x)).loss_lt_top_ae ((realizer L).c X))
  obtain ⟨e,⟨z,hz,w⟩,f⟩ := d.inter_open_nonempty _
    ((L.structured.orbit x U o).preimage (P.cont c))
    ⟨D.eye x,1,i,(one_smul _ _).trans (P.sample x).symm⟩
  let M := (e.loss ((realizer L).c X)).toReal
  obtain ⟨t,h⟩ := exists_gt (M / (ε/2))
  have ht : 0 < t := lt_of_le_of_lt (by unfold M; positivity) h
  have near : D.trace (z • x) X t / t < ε/2 := by
    rw [show z • x = _ from w,P.read c,div_lt_iff₀ ht]
    exact ((ENNReal.ofReal_le_iff_le_toReal f.ne).mp (e.trace_le_loss ..)).trans_lt
      ((div_lt_iff₀' (half_pos he)).mp h)
  have g := mul_pos z.scale_pos ht
  refine ⟨_,g,?_⟩
  have a : |D.trace x ((gust z).c X) (z.scale*t) / (z.scale*t)
      - D.trace x X (z.scale*t) / (z.scale*t)| < ε/2 :=
    hU hz _ (traceProbe (D.eye x) (realizer L).toMap g)
  erw [P.scale, mul_div_mul_left _ _ z.scale_pos.ne', abs_lt] at a
  linarith

omit [SlopeKit B.R] in
lemma Running.shorter (x X) {r} (hr : L.H.rk X < r) :
    ∃ t > 0, D.trace x X t / t < r := by
  let U := L.H.tors X
  obtain ⟨t,ht,k⟩ := short P x U.obj (sub_pos.mpr hr)
  rw [L.H.rk_exact U.short, IsTorsion.rk_eq, zero_add] at k
  have p : IsProbe (fun Y => D.trace x Y t / t) 1 :=
    traceProbe (D.eye x) (realizer L).toMap ht
  refine ⟨_,ht,(p.read.short_le U.short).trans_lt ?_⟩
  rw [p.bundle U.quot,one_mul]
  exact lt_sub_iff_add_lt.mp k

variable [Grid L]

lemma Running.cont_normalized (X) :
    Continuous fun z : L.Pt × ℝ≥0∞ => D.normalized z.1 X z.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x,s⟩
  change Tendsto _ _ (𝓝 (D.normalized x X s))
  have fst := continuous_fst.tendsto (x,s)
  have snd := continuous_snd.tendsto (x,s)
  rcases eq_or_ne s ∞ with rfl|ne
  · rw [D.norm_infinity]
    refine tendsto_order.mpr ⟨fun r hr => .of_forall fun z =>
      hr.trans_le (P.bounds ..).1, ?_⟩
    intro r hr
    obtain ⟨t,ht,k⟩ := P.shorter x X hr
    have ev : ∀ᶠ z in 𝓝 (x,(∞ : ℝ≥0∞)), D.trace z.1 X t / t < r :=
      ((((P.continuous_trace X).tendsto _).comp (fst.prodMk_nhds tendsto_const_nhds)).div_const t
        ).eventually (gt_mem_nhds k)
    filter_upwards [ev, snd.eventually (lt_mem_nhds
      (ENNReal.ofReal_lt_top (r := t)))] with z low late
    rcases eq_or_ne z.2 ∞ with e|f
    · rw [e,D.norm_infinity]; exact hr
    rw [D.norm_interior _ _ ⟨bot_le.trans_lt late,lt_top_iff_ne_top.mpr f⟩]
    exact (D.anti_ratio _ _ ht ((ENNReal.ofReal_le_iff_le_toReal f).mp late.le)).trans_lt low
  have sec := (ENNReal.continuousAt_toReal ne).tendsto.comp snd
  rcases eq_or_ne s 0 with rfl|h
  · rw [D.norm_zero]
    refine tendsto_order.mpr ⟨?_, fun r hr => ?_⟩
    · intro r hr
      rw [ENNReal.toReal_zero] at sec
      rw [← P.at_zero] at hr
      filter_upwards [(fst.prodMk_nhds sec).eventually (slope_lsc P.toPlays P.toReads X (x,0) r hr),
        snd.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ∞ from bot_lt_top))]
        with z (lt : r < D.slope z.1 X z.2.toReal) fin
      rcases eq_or_ne z.2 0 with e|k
      · rw [e,D.norm_zero]
        rwa [e,ENNReal.toReal_zero,P.at_zero] at lt
      rw [D.norm_interior _ _ ⟨pos_iff_ne_zero.mpr k,fin⟩]
      exact lt.trans_le ((le_div_iff₀ (ENNReal.toReal_pos k fin.ne)).mpr
        ((D.eye z.1).trace_bounds _ ENNReal.toReal_nonneg).1)
    · filter_upwards [(((Pt.continuous_apply X).tendsto x).comp fst).eventually
        (gt_mem_nhds hr)] with z hz
      exact (P.bounds ..).2.trans_lt hz
  have m : s ∈ Ioo 0 (∞ : ℝ≥0∞) := ⟨pos_iff_ne_zero.mpr h,lt_top_iff_ne_top.mpr ne⟩
  rw [D.norm_interior _ _ m]
  refine ((((P.continuous_trace X).tendsto _).comp (fst.prodMk_nhds sec)).div sec
    (ENNReal.toReal_pos h ne).ne').congr' ?_
  filter_upwards [snd.eventually (isOpen_Ioo.mem_nhds m)] with z hz
  exact (D.norm_interior _ _ hz).symm

lemma Running.endpoints : D.Endpoints := by
  constructor
  intro X
  rw [continuous_iff_continuousAt]
  rintro ⟨x,s⟩
  by_cases g : x.IsGeneric
  · change Tendsto _ _ (𝓝 (D.normalizedFull x X s))
    have k : D.normalizedFull x X s = L.H.rk X := dite_eq_right (not_not.mpr g)
    rw [k]
    have b (z : Point L.H × ℝ≥0∞) : D.normalizedFull z.1 X z.2 ∈ Icc (L.H.rk X) (z.1 X) := by
      unfold normalizedFull
      split
      · exact P.bounds ⟨_,_⟩ X z.2
      · exact ⟨le_rfl,z.1.rk_le X⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((g X) ▸ ((Point.continuous_apply X).comp continuous_fst).tendsto (x,s))
      (fun z => (b z).1) (fun z => (b z).2)
  · let y : L.Pt := ⟨x,g⟩
    apply ((Pt.embedding (D := L.D)).prodMap .id).continuousAt_iff (x := (y,s)) |>.mp
    exact (P.cont_normalized X).continuousAt.congr
      (.of_forall fun _ => (D.norm_ng ..).symm)

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue

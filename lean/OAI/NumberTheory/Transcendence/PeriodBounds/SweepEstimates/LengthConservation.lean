module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.SweepEndpoints
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.SweepConservation
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.GridEstimates
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.NormalizedStates
import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.PureClip
import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Limit
import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Metric
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.SweepValues

/-!
# Length conservation

Reductions to the measurement estimate. *Arithmetic estimates* §G4.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates

open Filter Topology Vec LimitStates
open scoped Kinetic ENNReal

/-- Inputs common to SweepEstimates from sweep onward. -/
class Compass : Prop where
  kinetic : Kinetic
  foot : FullBand.BandStepComparison
  scalars : FullBand.Scalars
  first : FirstVariation
  average : Vec.Average.{0}

namespace Compass
attribute [scoped instance] kinetic foot scalars first average
end Compass

open scoped Compass

theorem lengthComparison_holds : Kinetic → FullBand.BandStepComparison → FullBand.Scalars →
    FirstVariation → Vec.Average.{0} → Compass :=
  fun a b c d e => ⟨a,b,c,d,e⟩

variable [Digit]

/-! ## Rolling -/

section

open MeasureTheory

variable [Compass] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry] {t : Therm}
variable {P : PairGauge} (hP : Matches P) {x y : ComplexState A t Unit}

include hP

lemma roll_edge (k C : ℝ) (h : Edge x y) :
    Edge (roll k C x) (roll k C y) ∧ P.H (roll k C x) (roll k C y) ≤ P.H x y := by
  obtain ⟨b, hb⟩ := h.2.2
  have hs (s) : OrbitBound (pair (pane k C x s) (pane k C y s)) b :=
    Laws.domains.orbit_dial hb _
  have hc (s) : UnitaryPairBound (pane k C x s) (pane k C y s) b :=
    ⟨StateSpace.Maxwell.dial h.1 _, StateSpace.Maxwell.dial h.2.1 _, Meter.formulas.suCap_of (hs s)⟩
  have eq (s) : P.H (pane k C x s) (pane k C y s) = P.H x y :=
    (Laws.atA hP).dial (Meter.formulas.arc_of h) _
  have hx := pane_isL1 k C x
  have hy := pane_isL1 k C y
  refine ⟨⟨roll_maxwell h.1, roll_maxwell h.2.1, b, ?_⟩, ?_⟩
  · rw [roll_eq_bary, roll_eq_bary]
    exact (Vec.Average.atA hP).orbit hx hy (.of_forall hs)
  · rw [roll_eq_bary, roll_eq_bary]
    have est := ((Vec.Average.atA hP).jensen hx hy (.of_forall hc)).2.2
    simpa [eq] using est

lemma feathers {p : ℝ} (h : Edge x y) (hx : DilationSpeedBound x p) :
    let e := 1000 * (P.H x y + p^2)
    Feather P x (x.normalizedLow y) e ∧ Feather P x (x.normalizedHigh y) e := by
  have d := (Diamonds.atA hP).diamond' h hx
  have el := Laws.domains.edge.rev d.lo_edge
  have eh := Laws.domains.edge.rev d.hi_edge
  have h0 := (Meter.atA hP).nonneg (Meter.formulas.arc_of h)
  refine ⟨⟨d.lo_edge, d.lo_XY, .inr ?_⟩, ⟨d.hi_edge, d.hi_XY, .inl ?_⟩⟩
  · linear_combination d.reverse + X_nonneg hP eh + 1000 * h0
  · linear_combination d.reverse + Y_nonneg hP el + 1000 * h0

end

/-! ## Sweepability -/

variable {α : Type} {B : Batch α} {k : α → ℝ} {t t' : Therm} {P : PairGauge}

section
variable {x y : ComplexBandFamily B t Unit}

lemma Nest.good (hx : Nest B.U k x) : x.Good := by
  obtain ⟨_,h⟩ := hx
  exact Corral.good h

lemma Sweepable.left (h : Sweepable P B.U k x y) : Nest B.U k x := h.fst
lemma Sweepable.right (h : Sweepable P B.U k x y) : Nest B.U k y := h.snd

lemma Sweepable.edge (h : Sweepable P B.U k x y) : ∀ᶠ i in B.U, Edge (x i) (y i) :=
  (h.left.good.maxwell.and (h.right.good.maxwell.and h.orbit))

lemma Nest.length [B.VanishingBatch] [FullBand.Core] (hx : Nest B.U k x) :
    x.obj.length = B.eval fun i => (x i).length :=
  hx.good.shows.length.symm

variable [B.VanishingBatch] [Compass]

lemma Nest.dial (hk : Soil B k) (hx : Nest B.U k x) {z : α → ℝ} {C : ℝ}
    (hz : ∀ᶠ i in B.U, |z i| ≤ C * k i) : Nest B.U k (x.dial z) := by
  obtain ⟨a,hx⟩ := hx
  obtain ⟨b,hb⟩ := StateSpace.dial_close (ι := Unit × Bool) t.width a C
  use b
  filter_upwards [hk.high, hx, hz] with i hi hx hz
  exact ⟨StateSpace.Maxwell.dial hx.1 _, hb le_rfl hx.2 (by rwa [max_eq_right hi])⟩

lemma Nest.turn (hk : Soil B k) (hx : Nest B.U k x) (c : ℝ) : Nest B.U k (x.dial (fun _ => c)) :=
  hx.dial hk (hk.high.mono fun _ h => le_mul_of_one_le_right (abs_nonneg c) h)

lemma Nest.compare (hx : Nest B.U k x) (hy : Nest B.U k y) :
    Nest B.U k (x.lowOut y) ∧ Nest B.U k (x.highOut y) := by
  obtain ⟨a,hx⟩ := hx
  obtain ⟨b,hy⟩ := hy
  obtain ⟨c,hc⟩ := StateSpace.out_rate (ι := Unit × Bool) t.width (a+b)
  constructor <;> use c <;> filter_upwards [hx, hy] with i hx hy <;>
    obtain ⟨hl,hh,-⟩ := hc le_rfl (relax hx.2 (a.add_left b)) (relax hy.2 (a.add_right b))
  · exact ⟨StateSpace.Maxwell.lowOut hx.1 hy.1, hl⟩
  · exact ⟨StateSpace.Maxwell.highOut hx.1 hy.1, hh⟩

lemma Nest.normalized (hk : Soil B k) (hx : Nest B.U k x) (hy : Nest B.U k y) :
    Nest B.U k (x.normalizedLow y) ∧ Nest B.U k (x.normalizedHigh y) :=
  ⟨(hx.compare hy).1.turn hk _, (hx.compare hy).2.turn hk _⟩

lemma Nest.slice (hx : Nest B.U k x) (s : t.Span) :
    Nest B.U k (x.sliceLow s) ∧ Nest B.U k (x.sliceHigh s) := by
  obtain ⟨a,hx⟩ := hx
  obtain ⟨c,hc⟩ := StateSpace.slice_rate (ι := Unit × Bool) t.width a
  constructor <;> use c <;> filter_upwards [hx] with i hx
  · exact ⟨StateSpace.Maxwell.sliceLow hx.1 s, (hc le_rfl s hx.2).1⟩
  · exact ⟨StateSpace.Maxwell.sliceHigh hx.1 s, (hc le_rfl s hx.2).2.1⟩

lemma Nest.rebase (hx : Nest B.U k x) (ht : t'.width = t.width) :
    Nest B.U k (x.rebase t') := by
  obtain ⟨a,hx⟩ := hx
  exact ⟨a, hx.mono fun i hi => ⟨StateSpace.Maxwell.rebase hi.1 ht.symm, StateSpace.close_rebase ht.symm hi.2⟩⟩

def brushed (k : α → ℝ) (x : ComplexBandFamily B t Unit) : ComplexBandFamily B t Unit :=
  fun i => roll (k i) 0 (x i)

lemma Nest.brush (hk : Soil B k) (hx : Nest B.U k x) : Nest B.U k (brushed k x) := by
  obtain ⟨a,hx⟩ := hx
  obtain ⟨b,hb⟩ := roll_close a 0 t
  exact ⟨b, (hk.high.and hx).mono fun i h => ⟨roll_maxwell h.2.1, (hb h.1 h.2.2).1⟩⟩

namespace Sweepable

variable [∀ i, (B.arena i).Spry] (hP : Matches P) (hk : Soil B k)
include hP hk

lemma from_upper (hx : Nest B.U k x) (hy : Nest B.U k y) {z : α → ℝ}
    (hz : Tendsto (fun i => k i / Real.log (k i) * z i) B.U (𝓝 0))
    (h : ∀ᶠ i in B.U, Edge (x i) (y i) ∧ P.H (x i) (y i) ≤ z i) :
    Sweepable P B.U k x y := by
  refine ⟨hx, hy, h.mono (fun _ e => e.1.2.2), ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hz ?_ ?_ <;>
    filter_upwards [hk.high, h] with i hi h <;>
    have r0 : 0 ≤ k i / Real.log (k i) := div_nonneg (zero_le_one.trans hi)
      (Real.log_nonneg hi)
  · exact mul_nonneg r0 ((Meter.atA hP).nonneg (Meter.formulas.arc_of h.1))
  · exact mul_le_mul_of_nonneg_left h.2 r0

lemma lift (h : Sweepable P B.U k x y) {u v : ComplexBandFamily B t' Unit}
    (hu : Nest B.U k u) (hv : Nest B.U k v)
    (e : ∀ i, Edge (x i) (y i) →
      Edge (u i) (v i) ∧ P.H (u i) (v i) ≤ P.H (x i) (y i)) :
    Sweepable P B.U k u v :=
  from_upper hP hk hu hv h.cost (h.edge.mono e)

lemma brush (h : Sweepable P B.U k x y) :
    Sweepable P B.U k (brushed k x) (brushed k y) :=
  h.lift hP hk (h.left.brush hk) (h.right.brush hk) (fun _ => roll_edge hP _ _)

lemma low {u v : ComplexBandFamily B t Unit} (h : Sweepable P B.U k x y)
    (g : Sweepable P B.U k u v) :
    Sweepable P B.U k (x.lowOut u) (y.lowOut v) := by
  apply from_upper hP hk (h.left.compare g.left).1 (h.right.compare g.right).1
    (z := fun i => P.H (x i) (y i) + P.H (u i) (v i))
  · simpa only [mul_add, add_zero] using h.cost.add g.cost
  · filter_upwards [h.edge, g.edge] with i a b
    exact ⟨(Laws.domains.edge.compare a b false).1,
      H_low hP (Meter.formulas.arc_of a) (Meter.formulas.arc_of b)⟩

lemma slice (h : Sweepable P B.U k x y) (s : t.Span) :
    Sweepable P B.U k (x.sliceLow s) (y.sliceLow s) ∧
    Sweepable P B.U k (x.sliceHigh s) (y.sliceHigh s) := by
  obtain ⟨hl,hh⟩ := h.left.slice s
  obtain ⟨gl,gh⟩ := h.right.slice s
  refine ⟨h.lift hP hk hl gl ?_, h.lift hP hk hh gh ?_⟩ <;>
    intro i e <;>
    obtain ⟨a,b⟩ := Laws.domains.edge.slice e s <;>
    have cost := (Laws.atA hP).slice (Meter.formulas.arc_of e) s
  · exact ⟨a, le_trans (le_add_of_nonneg_right
      ((Meter.atA hP).nonneg (Meter.formulas.arc_of b))) cost⟩
  · exact ⟨b, le_trans (le_add_of_nonneg_left
      ((Meter.atA hP).nonneg (Meter.formulas.arc_of a))) cost⟩

lemma rebase (h : Sweepable P B.U k x y) (ht : t'.width = t.width) :
    Sweepable P B.U k (x.rebase t') (y.rebase t') :=
  h.lift hP hk (h.left.rebase ht) (h.right.rebase ht) fun _ e =>
    ⟨Laws.domains.edge.rebase e t' ht, ((Laws.atA hP).rebase (Meter.formulas.arc_of e) t' ht).le⟩

lemma dial (h : Sweepable P B.U k x y) {z : α → ℝ} {C : ℝ}
    (hz : ∀ᶠ i in B.U, |z i| ≤ C * k i) :
    Sweepable P B.U k (x.dial z) (y.dial z) :=
  h.lift hP hk (h.left.dial hk hz) (h.right.dial hk hz) fun i e =>
    ⟨Laws.domains.edge.dial e _, ((Laws.atA hP).dial (Meter.formulas.arc_of e) (z i)).le⟩

/-! ## Diamond reduction and length -/

variable (ht : 0 < t.width)
include ht

-- Reduction to Feather-pairs gives pairs comparable in order.
-- This lets us do the bootstrap in the macroscopic quotient:
--
-- Test node: 2 T |length difference| ≤ sq.
-- Comparable: sq ≤ T |length difference|.
private lemma read_feather (hx : Nest B.U k x) (hy : Nest B.U k y)
    {η : α → ℝ} (hη : Tendsto (fun i => k i / Real.log (k i) * η i) B.U (𝓝 0))
    (h : ∀ᶠ i in B.U, Feather P (x i) (y i) (η i))
    (order : x.obj ≤ y.obj ∨ y.obj ≤ x.obj) :
    x.obj.length = y.obj.length := by
  have held {z : ComplexBandFamily B t Unit} (hz : Nest B.U k z) : MeshScale.Held B.U k z := by
    obtain ⟨a,h⟩ := hz
    exact ⟨a, h.mono fun _ w => w.2⟩
  obtain ⟨E,F,r⟩ := MeshScale.double_reading hk.growth ht (held hx) (held hy) hP
  have free : B.eval (fun i => k i * η i) = 0 := by
    rw [B.eval_eq_zero_iff]
    refine hη.congr' (hk.weight.mono fun _ w => ?_)
    dsimp only
    rw [w, div_eq_inv_mul, mul_assoc]
  let z := algebraMap ℝ (Ht B.U) t.width * (x.obj.length - y.obj.length)
  have meas : 2 * |z| ≤ x.obj.sq y.obj := by
    have bound := B.eval_le_of_add_bound F
      ((r.and h).mono fun _ h => h.1 _ h.2)
    rw [B.eval_const_mul, B.eval_abs, B.eval_const_mul, B.eval_sub,
      ← hx.length, ← hy.length, map_ofNat,
      B.eval_add, B.eval_const_mul, free, mul_zero, add_zero] at bound
    rw [← hx.good.shows.sq hy.good.shows]
    exact bound
  have reverse : x.obj.sq y.obj ≤ |z| := by
    rcases order with e | e
    · refine (FullBand.sq_le_of_le e).trans ?_
      rw [← neg_sub, mul_neg]
      exact neg_le_abs z
    · rw [FullBand.sq_comm]
      exact (FullBand.sq_le_of_le e).trans (le_abs_self z)
  have ez : z = 0 := abs_nonpos_iff.mp (by linear_combination meas + reverse)
  exact sub_eq_zero.mp ((mul_eq_zero.mp ez).resolve_left ((map_ne_zero _).mpr ht.ne'))

/-- If x is slow enough, both normalized comparator outputs must read
the same length as x; in particular x,y have the same order class. -/
lemma dock (h : Sweepable P B.U k x y) {F : ℝ} (_hF : 0 ≤ F)
    (hs : ∀ᶠ i in B.U, DilationSpeedBound (x i) (F / Real.sqrt (k i))) :
    x.obj = y.obj := by
  let η i := 1000 * (P.H (x i) (y i) + (F / Real.sqrt (k i))^2)
  have hη : Tendsto (fun i => k i / Real.log (k i) * η i) B.U (𝓝 0) := by
    have term : Tendsto (fun i => F^2 / Real.log (k i)) B.U (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hk.growth)
    have lim := (h.cost.add term).const_mul 1000
    rw [add_zero, mul_zero] at lim
    refine lim.congr' ?_
    filter_upwards [hk.high] with i hi
    have k0 : 0 < k i := by linarith
    dsimp only [η]
    rw [div_pow, Real.sq_sqrt k0.le]
    field_simp
  obtain ⟨a, b⟩ := h.left.normalized hk h.right
  have e := read_feather hP hk ht h.left a hη
    ((h.edge.and hs).mono fun _ h => (feathers hP h.1 h.2).1)
    (.inr ((h.left.good.shows_normalizedLow h.right.good).eq.le.trans inf_le_left))
  have f := read_feather hP hk ht h.left b hη
    ((h.edge.and hs).mono fun _ h => (feathers hP h.1 h.2).2)
    (.inl (le_sup_left.trans (h.left.good.shows_normalizedHigh h.right.good).eq.ge))
  rw [(h.left.good.shows_normalizedLow h.right.good).eq] at e
  rw [(h.left.good.shows_normalizedHigh h.right.good).eq] at f
  exact le_antisymm
    ((FullBand.eq_of_length_le inf_le_left e.le).ge.trans inf_le_right)
    (le_sup_right.trans (FullBand.eq_of_length_le le_sup_left f.ge).ge)

lemma brush_equal (h : Sweepable P B.U k x y) :
    (brushed k x).obj = (brushed k y).obj := by
  apply (h.brush hP hk).dock hP hk ht (F := 32 * t.width) (by positivity)
  filter_upwards [hk.high, h.left.good.maxwell, h.left.good.localized] with i hi m loc
  refine ⟨by positivity, fun s => ?_⟩
  have := roll_slow (C := 0) m loc (zero_lt_one.trans_le hi) s 0
  rw [StateSpace.dial_zero, sub_zero] at this
  exact this

lemma length (h : Sweepable P B.U k x y) :
    x.obj.length = y.obj.length := by
  apply sub_eq_zero.mp
  rw [← sub_eq_zero.mpr (congrArg FullBand.length (h.brush_equal hP hk ht)),
      h.left.length, h.right.length, (h.left.brush hk).length, (h.right.brush hk).length,
      ← B.eval_sub, ← B.eval_sub]
  obtain ⟨_,a⟩ := h.left
  obtain ⟨_,b⟩ := h.right
  apply B.eval_congr
  filter_upwards [hk.high, a, b] with i hi a b
  exact (roll_length_diff a.2 b.2 hi).symm

/-! ## Conservation -/

lemma D {u v : ComplexBandFamily B t Unit} (h : Sweepable P B.U k x y)
    (g : Sweepable P B.U k u v) :
    x.obj.D u.obj = y.obj.D v.obj := by
  have e := (h.low hP hk g).length hP hk ht
  rw [(h.left.good.shows.lowOut g.left.good.shows).eq,
      (h.right.good.shows.lowOut g.right.good.shows).eq,
      FullBand.length_inf, FullBand.length_inf, h.length hP hk ht] at e
  exact sub_right_inj.mp e

end Sweepable
end

variable [Compass]

section

variable [B.VanishingBatch] {x y u v : ComplexBandFamily B t Unit}

private lemma D_clipped (hx : x.Good) (hy : y.Good) {s : ℝ} (hs : 0 ≤ s) (ht : s < t.width)
    {r q : t.Span} (hr : ↑r = t.l + s) (hq : ↑q = t.u - s)
    (hw : (t.bottom q).width = (t.top r).width) :
    x.obj.Dshift s y.obj =
      ((x.sliceHigh r).rebase (t.bottom q)).obj.D (y.sliceLow q).obj := by
  rw [((hx.shows.sliceHigh r).rebase hw).eq, (hy.shows.sliceLow q).eq,
    ← B.below_eq, ← FullBand.full_Dshift _ _ hs, ← FullBand.full_D, FullBand.full_rebase _ hw,
    FullBand.full_sliceHigh, FullBand.full_sliceLow,
    show (t.bottom q).l - (t.top r).l = -s from show t.l - r = -s by rw [hr]; ring,
    Obj.shift_sup, Obj.shift_anchor, hr, hq, show t.l + s + -s = t.l by ring]
  exact Obj.D_clip_shift x.obj.full_band.upper y.obj.full_band.lower s ht.le

variable [∀ i, (B.arena i).Spry]

lemma Sweepable.Dshift (hP : Matches P) (hk : Soil B k)
    (h : Sweepable P B.U k x y) (g : Sweepable P B.U k u v)
    {s : ℝ} (hs : 0 ≤ s) :
    x.obj.Dshift s u.obj = y.obj.Dshift s v.obj := by
  rcases le_or_gt t.width s with ht | ht
  · simp only [FullBand.Dshift, BandFamily.Dshift, StateSpace.Ds_zero ht]
  · have lt : s < t.u - t.l := ht
    let r : t.Span := ⟨t.l + s, by constructor <;> linarith⟩
    let q : t.Span := ⟨t.u - s, by constructor <;> linarith⟩
    have hw : (t.bottom q).width = (t.top r).width :=
      show t.u - s - t.l = t.u - (t.l + s) by ring
    have hw' : 0 < (t.bottom q).width := show 0 < t.u - s - t.l by linarith
    rw [D_clipped h.left.good g.left.good hs ht rfl rfl hw,
        D_clipped h.right.good g.right.good hs ht rfl rfl hw]
    exact ((h.slice hP hk r).2.rebase hP hk hw).D hP hk hw' (g.slice hP hk q).1

/-! ## Assembly -/

lemma wrist (hP : Matches P) (hk : Soil B k) (ht : 0 < t.width) :
    SweepTheorem B.arena t P B.U k where
  length h := hk.eval.mp (by rw [← h.left.length, ← h.right.length]; exact h.length hP hk ht)
  comparison h g s hs := by
    constructor
    · filter_upwards [h.left.good.localized, h.right.good.localized, g.left.good.localized,
        g.right.good.localized] with i hx hy hu hv
      exact ⟨StateSpace.Ds_lt_top hs hx hu, StateSpace.Ds_lt_top hs hy hv⟩
    · have e := h.Dshift hP hk g hs
      rw [← h.left.good.shows.Dshift g.left.good.shows hs,
          ← h.right.good.shows.Dshift g.right.good.shows hs] at e
      exact hk.eval.mp e

end

omit [Compass] in
lemma Sweepable.mono {A : α → Arena} {l m : Filter α} {x y : ∀ i, ComplexState (A i) t Unit}
    (h : Sweepable P l k x y) (hm : m ≤ l) : Sweepable P m k x y := by
  obtain ⟨⟨a,f⟩,⟨b,g⟩,p,q⟩ := h
  exact ⟨⟨a, hm f⟩, ⟨b, hm g⟩, hm p, q.mono_left hm⟩

lemma sweep_any (A : α → Arena) [∀ i, (A i).FlagInterpolation] [∀ i, (A i).Fold] [∀ i, (A i).Spry]
    (ht : 0 < t.width) (hP : Matches P) (l : Filter α) (hk : Tendsto k l atTop) :
    SweepTheorem A t P l k := by
  have lift (U : Ultrafilter α) (hU : ↑U ≤ l) : SweepTheorem A t P U k := by
    let := ground_fervent A (hk.mono_left hU)
    let : ∀ i, ((ground U A k).arena i).Spry := fun i => inferInstanceAs (A i).Spry
    exact wrist hP (ground_soil A (hk.mono_left hU)) ht
  constructor
  · intro x y h
    rw [tendsto_iff_ultrafilter]
    exact fun U hU => (lift U hU).length (h.mono hU)
  · intro x y u v h g s hs
    constructor
    · obtain ⟨_,hx⟩ := h.fst
      obtain ⟨_,hy⟩ := h.snd
      obtain ⟨_,hu⟩ := g.fst
      obtain ⟨_,hv⟩ := g.snd
      filter_upwards [hx,hy,hu,hv] with i hx hy hu hv
      exact ⟨StateSpace.Ds_lt_top hs (tame hx.2) (tame hu.2), StateSpace.Ds_lt_top hs (tame hy.2) (tame hv.2)⟩
    · rw [tendsto_iff_ultrafilter]
      exact fun U hU => ((lift U hU).comparison (h.mono hU) (g.mono hU) s hs).2

omit [Digit] [Compass] in
theorem sweep_holds : Compass → SweepClaim := by
  intro _
  exact {
    meter := Meter.canonical
    sweep := fun A _ _ _ _ ht _ hP l _ hk => sweep_any A ht hP l hk
  }

omit [Compass] in
lemma of_cheap {K : OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.LogScale B.U} {x y : ComplexBandFamily B t Unit}
    (h : Grid.Cheap P K x y) : Sweepable P B.U K.height x y := by
  obtain ⟨a,ha⟩ := h.loc_left
  obtain ⟨b,hb⟩ := h.loc_right
  exact ⟨⟨a, h.left.maxwell.and ha⟩, ⟨b, h.right.maxwell.and hb⟩, h.orbit, h.cost⟩

omit [Digit] [Compass] in
theorem conservation_holds : Compass → Conservation := by
  intro _
  constructor
  intro _ _ P hP α B _ _ K wt t ht x y u v h g z hz
  obtain ⟨_,hc⟩ := hz
  have hk := Soil.of_trace wt
  rw [← (h.left.shows.dial z).eq, ← (h.right.shows.dial z).eq]
  exact ((of_cheap h).dial hP hk hc).D hP hk ht (of_cheap g)

end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates

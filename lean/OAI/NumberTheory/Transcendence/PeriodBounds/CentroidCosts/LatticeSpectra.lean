module

public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Probability.Moments.Variance
public import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.GateCriteria
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.WireEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ResourceBounds
import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Series
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.VolumeBounds
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.VolumeLimit
import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.CostTotals
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Admissibility
public import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Moments
import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.Relative
import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.CompactMoments

/-!
# One-site lattice spectra

Empirical calls in the cloud lattice.
Sum lemma below adapts the argument of
Schanuel.Presentation.CellSum, OperatorBounds FuseProof `op`,
Width addition as in CellArrow ComparableDims.

Here one argument with an exact scalar switch works for both places,
unifying the techniques used to control costs at the origin and extending
from the centered dials of MatrixIso Act (where the archimedean action
is studied on cells) to general surjections from same-location wires.

`raw` pairs TensorArrays Literal `Scroll.vol_lat` style calculation with
OperatorBounds Valid `lat_push` (here allowing arbitrary matrix entries).
`tally_wire` uses Presentation Borne (cf TensorArrays Round); `vol_push_wire`
also cf OperatorBounds FuseProof `vol_wireLat`. `wire_call_formula` uses
the universal property as for `merge` in Lat (opposite column order),
and cf VolumeComparison Skip Act on using cash to shift. `thin`: see PeriodRelations MatrixIso Act
`thin_dial`; here we get limit existence via compactness in measure space.
`bounded` / `fourth` as in MatrixIso Drift.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open Matrix OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice
open Filter Topology
open scoped Classical

variable {ι : Type}

lemma ValuedScale.Width.add {m : ValuedScale ι} {d : Bulk ι} {X Y : Frame ι}
    (hx : m.Width d X) (hy : m.Width d Y) : m.Width d (X.sum Y) := by
  simp only [Width, Frame.dim_sum, add_div]
  exact Cap.add hx hy

lemma ValuationType.probeOn (f : ValuationType) {A B : Type} [Fintype A] [Fintype B]
    {p : A → B} (hp : Function.Injective p) : f.On (probe p) 1 := by
  cases f
  · exact probe_op hp
  · exact probe_opₚ _

variable [Hot] (C : PriceSystem ι)

lemma PriceSystem.sum_wireLat {d : Bulk ι} {X Y : Frame ι} (hx : C.Width d X) (hy : C.Width d Y)
    {z : ι → ℝ} (h : C.Site z) :
    (C.wireLat hx h).sum (C.wireLat hy h) = C.wireLat (hx.add hy) h := by
  symm
  apply eq_of_le_of_vol
  · rw [AmbientLattice.le_sum]
    constructor
    · refine AtomicWire.tight _ _ _ _ (.of_on (.of_forall fun i => ?_))
      convert C.fire.probeOn (@Sum.inl_injective (X i) (Y i)) using 1
      ext a (b|b) <;> simp [probe, Matrix.one_apply]
    · refine AtomicWire.tight _ _ _ _ (.of_on (.of_forall fun i => ?_))
      convert C.fire.probeOn (@Sum.inr_injective (X i) (Y i)) using 1
      ext a (b|b) <;> simp [probe, Matrix.one_apply]
  · simp [AmbientLattice.vol_sum, AtomicWire.vol_wireLat]

private lemma tally_wire (o : Wheel) {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    [Nonempty X] (z : ℝ) (M : Matrix Y X ℂ) (h : Surj M) :
    o.tally ((Gen.wire z X).pp.push M h) = o.t * o.fire.rowLog M := by
  rw [← GHZ.pp_push, Wheel.tally_pp]
  cases o using Wheel.split
  · refine (Gen.total_atom _ _ z (PortLayout.atom_bank ..)).trans ?_
    dsimp only [Gen.push]; rw [Gen.wire_mat, Matrix.mul_one]
    rfl
  · refine (Gen.total_atomₚ _ _ z (PortLayout.atom_bank ..)).trans ?_
    dsimp only [Gen.push]; rw [Gen.wire_mat, Matrix.mul_one]
    rfl

private lemma raw {X : Frame ι} {d : Bulk ι} (p : Scroll C.mood d X)
    (Y : Frame ι) (M : Mats Y X) (h : ∀ i, Surj (M i)) :
    vol ((p.lat C).push Y M h) = OAI.Analysis.trim C.ultra
      (fun i => (C.wheel i).tally ((p.pp i).push _ (h i)) / d i) := by
  cases C using PriceSystem.split with
  | arch b u c => exact (congrArg vol ((p.arch u c).push_lat ..).symm).trans (Rep.vol_lat _)
  | frost b _ u c => exact (congrArg vol ((p.frost u c).push_lat ..).symm).trans (ValuedPresentation.vol_lat _)

lemma vol_push_wire {X : Frame ι} [∀ i, Nonempty (X i)] {d : Bulk ι} (hx : C.Width d X)
    {z : ι → ℝ} (hz : C.Site z) (Y : Frame ι) (M : Mats Y X) (h : ∀ i, Surj (M i)) :
    vol ((C.wireLat hx hz).push Y M h) =
      OAI.Analysis.trim C.ultra (fun i => C.t i * C.fire.rowLog (M i) / d i) := by
  rw [PriceSystem.wireLat, raw]
  congr 1
  funext i
  change (C.wheel i).tally ((AtomicWire.bare (z i) (X i)).pp.push _ (h i)) / _ = _
  rw [AtomicWire.bare_wire, tally_wire]

section
variable {X : Frame ι} {Y : Reg ι}
open scoped BigOperators

lemma wire_call_formula (hx : C.Width Y.bulk X) {z : ι → ℝ} (hz : C.Site z)
    (M : Mats Y.toFrame X) (h : ∀ i, Surj (M i))
    (c : ι → ℂ) (hc : ∀ i, c i ≠ 0) {s : ℝ}
    (hs : Tendsto (fun i => C.t i * Real.log (C.v (c i))) C.U (𝓝 (-s))) :
    call (C.wireLat (cap_dim C.U Y) hz) ((C.wireLat hx hz).push Y M h) s =
      OAI.Analysis.trim C.ultra (fun i => C.t i * C.fire.rowLog
        (fromCols (1 : Matrix (Y i) (Y i) ℂ) (c i • M i)) / Fintype.card (Y i)) := by
  have hy : C.Width Y.bulk Y := cap_dim C.U Y
  rw [call_eq_gap, gap, AtomicWire.vol_wireLat, sub_zero,
    ← AmbientLattice.push_cash _ hy c hc hs, sup_comm]
  have : ∀ i, Nonempty ((Y.toFrame.sum X) i) := fun i =>
    (inferInstance : Nonempty (Y i)).map Sum.inl
  refine Eq.trans ?_ (vol_push_wire C (hy.add hx) hz _ _
    (fun i => ValuationType.surj_pad (c i • M i)))
  congr 1
  apply eq_of_forall_ge_iff
  intro
  rw [sup_le_iff, AmbientLattice.push_le, AmbientLattice.push_arrow, AmbientLattice.push_le, ← C.sum_wireLat hy hx,
    AmbientLattice.arrow_cols]
  simp only [Matrix.smul_mul, Matrix.one_mul]
  rw [← AmbientLattice.arrow_one_iff]; rfl

lemma wire_call (hx : C.Width Y.bulk X) {z : ι → ℝ} (hz : C.Site z)
    (M : Mats Y.toFrame X) (h : ∀ i, Surj (M i))
    {p : ∀ i, Y i → ℝ} (hp : ∀ᶠ i in C.U, C.fire.Pitched (M i) (p i))
    (s : ℝ) :
    call (C.wireLat (cap_dim C.U Y) hz) ((C.wireLat hx hz).push Y M h) s =
      OAI.Analysis.trim C.ultra (fun i => 𝔼 j, (C.t i * p i j - s)⁺) := by
  let c i := C.fire.exactKey (-s / C.t i)
  have hc (i) : c i ≠ 0 := ValuationType.key_ne _
  have hs (i) : C.t i * Real.log (C.v (c i)) = -s := by
    simp [ValuedScale.v, c, mul_div_cancel₀ _ (C.t_pos i).ne']
  rw [wire_call_formula C hx hz M h c hc (tendsto_const_nhds.congr fun i => (hs i).symm),
    OAI.Analysis.trim_eq_iff]
  refine squeeze_zero' ?_ ?_ (show Tendsto (fun i => C.t i / 2 * Real.log 2) C.U (𝓝 0) by
    simpa using (C.t_zero.div_const 2).mul_const (Real.log 2))
  · exact hp.mono fun i hi => (hi.rowLog_call (C.t_pos i) (hc i) (hs i)).1
  · exact hp.mono fun i hi => (hi.rowLog_call (C.t_pos i) (hc i) (hs i)).2.1

structure CentroidCosts.Mirror {C : PriceSystem ι} (x y : Ground C Y) (s : ∀ i, Y i → ℝ) : Prop where
  volume : vol y - vol x = OAI.Analysis.trim C.ultra (fun i => 𝔼 j, s i j)
  call (r : ℝ) : call x y r = OAI.Analysis.trim C.ultra (fun i => 𝔼 j, (s i j - r)⁺)

lemma CentroidCosts.Mirror.symm {C : PriceSystem ι} {x y : Ground C Y} {s} (h : Mirror x y s) :
    Mirror y x (-s) where
  volume := by
    rw [← neg_sub, h.volume, ← OAI.Analysis.trim_neg]
    simp
  call r := by
    have k := call_reflect x y (-r)
    rw [neg_neg] at k
    apply sub_right_injective (b := ShiftedLattice.call x y (-r))
    beta_reduce
    rw [k,
      vol_shift_of_origin (zeroPt C Y), liftH_ht, ← sub_sub, h.volume, h.call,
      ← OAI.Analysis.trim_const, ← OAI.Analysis.trim_sub, ← OAI.Analysis.trim_sub]
    congr 1
    funext i
    rw [← Finset.expect_sub_distrib]
    have e (j : Y i) : (s i j - -r)⁺ - ((-s) i j - r)⁺ = s i j - -r := by
      rw [show (-s) i j - r = -(s i j - -r) by simp; abel]
      exact posPart_sub_negPart _
    simp_rw [e, Finset.expect_sub_distrib]
    simp

lemma wire_mirror (hx : C.Width Y.bulk X) {z : ι → ℝ} (hz : C.Site z)
    (M : Mats Y.toFrame X) (h : ∀ i, Surj (M i))
    {p : ∀ i, Y i → ℝ} (hp : ∀ᶠ i in C.U, C.fire.Pitched (M i) (p i)) :
    CentroidCosts.Mirror (C.wireLat (cap_dim C.U Y) hz) ((C.wireLat hx hz).push Y M h)
      (fun i j => C.t i * p i j) where
  volume := by
    have : ∀ i, Nonempty (X i) := fun i =>
      Fintype.card_pos_iff.mp (Fintype.card_pos.trans_le (h i).card_le)
    rw [vol_push_wire, AtomicWire.vol_wireLat, sub_zero]
    apply OAI.Analysis.trim_congr
    filter_upwards [hp] with i hi
    rw [hi.rowLog_eq, Finset.expect_eq_sum_div_card, Finset.mul_sum]
    rfl
  call := wire_call C hx hz M h hp

end

lemma Twist.mirror {X Y : Safe C.mood} (g : Twist X Y)
    {p : ∀ i, Y i → ℝ} (hp : ∀ᶠ i in C.U, C.fire.Pitched (g.mat i) (p i)) :
    CentroidCosts.Mirror (zeroPt C Y) (g.move C (zeroPt C X)) (fun i j => C.t i * p i j) := by
  have hx : C.Width Y.bulk X := by rw [← g.bulk_eq]; exact cap_dim ..
  rw [← AtomicWire.origin C Y, ← AtomicWire.origin C X, move,
    PriceSystem.originLat, PriceSystem.originLat, AtomicWire.wireLat_rescale C _ hx]
  exact wire_mirror C hx _ g.mat g.surj hp

open scoped BigOperators

namespace CentroidCosts.Mirror
variable {C} {Y : Reg ι} {s : ∀ i, Y i → ℝ} {x y : Ground C Y}

abbrev Modest (C : PriceSystem ι) {Y : Reg ι} (s : ∀ i, Y i → ℝ) :=
  ∃ L : ℝ, ∀ᶠ i in C.U, 𝔼 j, (s i j)^2 ≤ L

section
omit [Hot]
lemma Modest.neg (b : Modest C s) : Modest C (-s) := by simpa [Modest] using b

lemma modest_fourth (h : ∃ L : ℝ, ∀ᶠ i in C.U, 𝔼 j, (s i j)^4 ≤ L) :
    Modest C s := by
  obtain ⟨L,h⟩ := h
  refine ⟨1 + L, h.mono fun i hi => ?_⟩
  have e (j) : (s i j)^2 ≤ 1 + (s i j)^4 := by nlinarith [sq_nonneg ((s i j)^2 - 1)]
  refine (Finset.expect_le_expect (fun j _ => e j)).trans ?_
  simpa [Finset.expect_add_distrib] using hi

private lemma cost (b : Modest C s) :
    ∃ A, ∀ᶠ i in C.U, HasCost (·^2) (sample (s i)) A :=
  ⟨_, b.choose_spec.mono fun i hi => ⟨integrable_sample .., by rwa [integral_sample]⟩⟩
end

lemma thin (h : Mirror x y s) (b : Modest C s) : Thin x y := by
  obtain ⟨A,q⟩ := cost b
  obtain ⟨μ,-,l⟩ := (compact_second A).ultrafilter_le_nhds'
    (C.U.map (fun i => sample (s i))) q
  have law : HingeLaw C.U s (curve μ) := by
    refine ⟨fun r => ?_, b⟩
    apply (tendsto_curve_second l q r).congr
    intro i
    rw [curve, integral_sample]; rfl
  refine ⟨_, law.integrable 0, fun r _ => ?_⟩
  rw [h.call, liftH_ht]
  exact (OAI.Analysis.trim_tendsto_iff.mpr (law.lim r)).le

lemma same (h : Mirror x y s) (b : Modest C s) : Same x y :=
  ⟨h.thin b, h.symm.thin b.neg⟩

variable {u v : Room C Y} (m : Mirror u.val v.val s)
include m

lemma mean : Tendsto (fun i => 𝔼 j, s i j) C.U (𝓝 (vol v - vol u)) := by
  apply (OAI.Analysis.trim_tendsto_iff (U := C.ultra)).mp
  rw [← m.volume, ← liftH_ht, map_sub, Component.liftH_vol, Component.liftH_vol]

lemma limits (r : ℝ) :
    Tendsto (fun i => 𝔼 j, (s i j - r)⁺) C.U (𝓝 (ShiftedLattice.call u v r)) := by
  apply (OAI.Analysis.trim_tendsto_iff (U := C.ultra)).mp
  rw [← m.call, ← liftH_ht, Component.liftH_call]

lemma law (b : Modest C s) : HingeLaw C.U s (ShiftedLattice.call u v) :=
  ⟨m.limits, b⟩

lemma weak (b : Modest C s) :
    Tendsto (fun i => sample (s i)) C.U (𝓝 (relativeP u v)) := by
  obtain ⟨A,q⟩ := cost b
  refine weak_of_curve (integrable_relative u v) q (fun r => ?_)
  change Tendsto _ _ (𝓝 (curve (relative u v) r))
  rw [curve_relative]
  exact (m.limits r).congr fun i => by rw [curve, integral_sample]

lemma bounded (b : Modest C s) :
    ∃ A, dist u v ^ 2 ≤ A ∧ Tendsto (fun i => 𝔼 j, (s i j)^2) C.U (𝓝 A) := by
  have l := (m.law b).tendsto_second (m.symm.law b.neg)
  exact ⟨_, (m.law b).dist_sq_le (m.symm.law b.neg) (fun ε he =>
    l.eventually (ge_mem_nhds (lt_add_of_pos_right _ he))), l⟩

lemma fourth (h : ∃ L : ℝ, ∀ᶠ i in C.U, 𝔼 j, (s i j)^4 ≤ L) :
    Tendsto (fun i => 𝔼 j, (s i j)^2) C.U (𝓝 (dist u v ^ 2)) :=
  let b := modest_fourth h
  (m.law b).tendsto_dist_sq (m.symm.law b.neg) h

end CentroidCosts.Mirror

variable {X Y : Safe C.mood}

lemma Twist.squared (g : Twist X Y) (p : ∀ i, Y i → ℝ)
    (h : ∀ᶠ i in C.U, C.fire.Pitched (g.mat i) (p i))
    (h4 : ∃ L : ℝ, ∀ᶠ i in C.U, 𝔼 j, (C.t i * p i j)^4 ≤ L) :
    ∃ a : g.Active C,
      Tendsto (fun i => 𝔼 j, (C.t i * p i j)^2) C.U (𝓝 (g.displacement C a ^ 2)) := by
  have m := g.mirror C h
  refine ⟨m.same (CentroidCosts.Mirror.modest_fourth h4), ?_⟩
  unfold displacement
  exact CentroidCosts.Mirror.fourth m h4

lemma Mov.squared (g : Mov X Y) (p : ∀ i, Y i → ℝ)
    (h : ∀ᶠ i in C.U, C.fire.Pitched (g.mat i) (p i)) :
    Tendsto (fun i => 𝔼 j, (C.t i * p i j)^2) C.U
      (𝓝 (g.displacement C (g.always_active C) ^ 2)) := by
  obtain ⟨_,l⟩ := Twist.squared C g.toTwist p h (g.pitch_pow_bound h 4)
  exact l

end OAI.NumberTheory.Transcendence.PeriodBounds

/-!
# L² rows: product law

Independent pairing at pitches. In particular exact displacement²
formula at joint gate knots built this way, despite possible escape of
second moment. Related doubling argument PeriodRelations MatrixIso Balance with
weaker distance estimate sufficient for sublinearity; compare its
and MatrixIso Matrix's admittance-under-replication calculations for
Modest pair bound below.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice
open Filter Topology MeasureTheory

namespace CentroidCosts

lemma sample_pair {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (x : I → ℝ) (y : J → ℝ) :
    sample (fun p : I × J => x p.1 + y p.2) =
      ((sample x).prod (sample y)).map (fun p => p.1 + p.2) := by
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_sample, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_prod, integral_map (by fun_prop)
      (f.continuous.aestronglyMeasurable), integral_prod]
  · simp_rw [integral_sample, ← Finset.univ_product_univ, Finset.expect_product]
  · exact (f.integrable _).comp_measurable (by fun_prop)

open ProbabilityTheory
variable {ι : Type}

namespace Mirror

variable {C : PriceSystem ι} {X Y : Reg ι} {a : ∀ i, X i → ℝ} {b : ∀ i, Y i → ℝ}

open scoped BigOperators in
lemma Modest.pair (h : Modest C a) (k : Modest C b) :
    Modest C (Y := X.prod Y) (fun i p => a i p.1 + b i p.2) := by
  obtain ⟨A,h⟩ := h
  obtain ⟨B,k⟩ := k
  refine ⟨2 * (A + B), ?_⟩
  filter_upwards [h,k] with i hi ki
  change 𝔼 p : X i × Y i, (a i p.1 + b i p.2)^2 ≤ _
  refine (Finset.expect_le_expect (fun p _ => add_sq_le ..)).trans ?_
  simp only [← Finset.mul_expect, Finset.expect_add_distrib,
    ← Finset.univ_product_univ, Finset.expect_product]
  simpa using mul_le_mul_of_nonneg_left (add_le_add hi ki) (by norm_num : (0:ℝ) ≤ 2)

variable [Hot] {x x' : Room C X} {y y' : Room C Y} {z z' : Room C (X.prod Y)}
  (h : Mirror x.val x'.val a) (k : Mirror y.val y'.val b)
  (l : Mirror z.val z'.val (fun i p => a i p.1 + b i p.2))
include h k l

lemma price_pair :
    vol z' - vol z = vol x' - vol x + (vol y' - vol y) := by
  refine tendsto_nhds_unique l.mean ((h.mean.add k.mean).congr ?_)
  intro i
  change _ = Finset.expect (Finset.univ (α := X i × Y i))
    (fun p => a i p.1 + b i p.2)
  simp [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_add_distrib]

lemma relative_pair (u : Modest C a) (v : Modest C b) :
    relative z z' = ((relative x x').prod (relative y y')).map (fun p => p.1 + p.2) := by
  have r := (ProbabilityMeasure.continuous_map (continuous_fst.add continuous_snd)).tendsto _
    |>.comp ((ProbabilityMeasure.continuous_prod.tendsto _).comp
      ((h.weak u).prodMk_nhds (k.weak v)))
  have e := tendsto_nhds_unique (l.weak (u.pair v))
    (r.congr fun i => (sample_pair (a i) (b i)).symm)
  exact congrArg ProbabilityMeasure.toMeasure e

omit h k l in
private lemma var (x x' : Room C X) :
    variance id (relative x x') = dist x x' ^ 2 - (vol x' - vol x)^2 := by
  rw [variance_eq_sub (memLp_relative ..)]
  simp [second_relative, relative_mean]

lemma distance_pair (u : Modest C a) (v : Modest C b) :
    dist z z' ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 +
      2 * (vol x' - vol x) * (vol y' - vol y) := by
  have e : variance id (relative z z') =
      variance id (relative x x') + variance id (relative y y') := by
    rw [h.relative_pair k l u v, variance_map (by fun_prop) (by fun_prop)]
    have eqn := variance_add_prod (memLp_relative x x') (memLp_relative y y')
    exact eqn
  rw [var, var, var, h.price_pair k l] at e
  linarith

end Mirror
end CentroidCosts

open CentroidCosts

/-- Empirical L² rows of mean tending to zero imply all the
elementary gate criteria. -/
lemma Twist.damped {ι : Type} [Hot] (C : PriceSystem ι) {X Y : Safe C.mood}
    (g : Twist X Y) (p : ∀ i, Y i → ℝ)
    (hp : ∀ᶠ i in C.U, C.fire.Pitched (g.mat i) (p i))
    (b : MatrixIso.Admissible C.U Y.toFrame (fun i j => C.t i * p i j)) :
    g.ControlsDisplacement C := by
  have m := g.mirror C hp
  refine ⟨m.same b.bdd, ?_, fun r w => ?_⟩
  · rw [← sub_zero (vol _), ← IsOrigin.vol_origin (o := zeroPt C Y), m.volume,
      IsOrigin.vol_origin]
    exact OAI.Analysis.trim_zero b.center
  · let x := roomO C Y
    let y : Room C Y := ⟨_,r⟩
    let u := roomO C (Y.prod Y)
    let v : Room C (Y.prod Y) := ⟨_,w⟩
    change Mirror x.val y.val _ at m
    have n := (g.par g).mirror C (hp.mono fun _ h => h.tensor h)
    simp only [mul_add] at n
    change Mirror u.val v.val _ at n
    change dist u v ^ 2 ≤ 2 * dist x y ^ 2
    rw [m.distance_pair m n b.bdd b.bdd, tendsto_nhds_unique m.mean b.center]
    exact le_of_eq (by ring)

theorem DisplacementTheory.assembly : DisplacementTheory where
  mov_ok _ h := h.ok
  ok C := {
    fixes := Twist.fixes_tight C
    dial := fun _ z hz h _ =>
      Twist.damped C _ (fun i j => Real.log (C.fire.v (z i j)))
        (.of_forall fun i => ValuationType.pitched_diag (hz i)) h
    active := Mov.always_active C }

end OAI.NumberTheory.Transcendence.PeriodBounds

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tuning
public import OAI.NumberTheory.Langlands.LatticeModifications.FestivalAlignment
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Staves
public import OAI.NumberTheory.Langlands.LatticeModifications.Tier
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Wool
public import OAI.NumberTheory.Langlands.LatticeModifications.Encore
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedGrowth

/-!
# Readability throughout sites/station tiers

Reader supplement only. Gives a precise criterion for which waveform
expressions follow the physical recipes and proves availability
(on bounded sites, resp. tiers).
Station clearing argument as in `../Duration/Closure` (`clearance`).

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open ArithmeticIntersections Arith Filter

namespace Acoustic

variable [HaveSys] {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [LengthComplete B.R.G] (f : Festival B T R) {p : Nat.Primes}

/-- Certification for a single waveform (k: error power).

Readout via waveform recipes needs also Calibrated and context (house etc.),
as in the usage theorem with f.Headliner.
-/
structure Pass {Leg : Type} [Fintype Leg] {c : ClockData Leg} {h : Chassis c}
    {m} {l : Micro.Leaf m} (k : ℕ) (x : Chip) (S : h.Songs p m l) : Prop where
  fits (r) : f.tuner.Fits m (h.Axis m l r)
  clear : S.Clear
  fired : Fired m
  ripe (r) : Compression.Ripe m (h.msg f.tuner m l r)
  pitched (e : (B.prime p).Eval) :
    (f.choir e).Pitched f.tuner (f.sky.gen.pull (R 1)) x S
  plays (t) (ht : 0 ≤ t) : f.Plays k x S t
  aligned (e : (B.prime p).Eval) :
    m.Aligned (fun t => f.sky.eval e (f.recorded x S t)) (m.alignError k)

open Compression in
/-- Activation deficit of actual messages satisfies tolerance. -/
lemma Pass.cost
    {Leg : Type} [Fintype Leg] {c : ClockData Leg} {h : Chassis c}
    {m} {l : Micro.Leaf m} {k : ℕ} {x : Chip} {S : h.Songs p m l}
    {f : Festival B T R} (hp : Pass f k x S)
    (cal : f.Calibrated p) (e : (B.prime p).Eval) (r)
    {t : ℝ} (ht : 0 ≤ t) (w : PosReal)
    {E : Traj.Env p (h.Axis m l r)} (b : E.Bounds (S r) t) :
    Compression.cost (h.msg f.tuner m l r) E.dest t
      (E.point ((f.choir e).model w) (S r).M t) ≤ m.soot * t * w :=
  (hp.fired.shell ((cal.choir e).player w) (hp.ripe r)).played_cost (hp.clear r).2 ht b

open FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {y : ℕ → S.QuakeShape}

/-- On bounded sites of this setup, with this chip. -/
def siteLaw (l : S.Scope p) (x : Chip) : Prop :=
  ∀ (k n : ℕ) (C : ℝ), ∀ᶠ m in comap Micro.M atTop,
    ∀ {q : l.Quake} {s} {t : S.clock.Color}, t ∈ closure {u | Ordered p q.shape s u} →
      ‖t‖ ≤ C → ∀ z : q.Site s, z.string.Bounded n → z.label ∈ S.levels n →
        ∀ j, Pass f k x (z.songs t m j)

variable {l : S.Scope p} {I : Type*} {U : UFrame I}

/-- On a particular station word. -/
def stationLaw (r : Station I l y) (A : Badges) (U : UFrame I) : Prop :=
  ∀ k n : ℕ, ∀ᶠ i in U.f,
    (r.s i).Strict p (fun z => (y z).order) A ∧
    ∀ X, r.Allows A n i X → ∀ (b : A) j, Pass f k (r.x b.val) (r.joints A i X b j)

open Real _root_.Topology

section

omit [HaveSys]

private abbrev radar : Filter Micro := comap Micro.M atTop

private theorem lg : Tendsto Micro.lg radar atTop :=
  tendsto_log_atTop.comp tendsto_comap

lemma fit (t : Tuner) (ι : Type) [Fintype ι] : ∀ᶠ m in comap Micro.M atTop, t.Fits m ι := by
  have ln : 0 < log 2 := log_pos (by norm_num)
  have pw := (tendsto_pow_atTop (by decide : 98 ≠ 0)).comp lg
  filter_upwards [pw.eventually (eventually_ge_atTop ((t.width ι).C / log 2))] with m h
  rw [Tuner.Fits, ← le_log_iff_exp_le (by positivity), log_pow]
  calc
    _ ≤ (m.lg ^ 98 * log 2) * m.lg ^ 102 := by
      gcongr
      exact (div_le_iff₀ ln).mp h
    _ = m.lg ^ 200 * log 2 := by ring
    _ ≤ _ := by
      gcongr
      exact Nat.le_ceil _

private theorem coarse : Tendsto Micro.coarse radar atTop := by
  have t : Tendsto (fun x : ℝ => exp x / x) atTop atTop := by
    simpa using Real.tendsto_exp_div_pow_atTop 1
  exact t.comp ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp lg)

end

variable {f}

open Compression in
theorem site
    [SlopeTensor B.R] [NeutralTensor B.R] [GenericKit.{0}]
    [VelocityKit.{0}] [(B.prime p).Central] [ThermalAPI] [ThermalNaturalAPI]
    (enc : Encore (B.prime p)) (rect : f.Recorded p)
    (cal : f.Calibrated p) (hf : (f.fleet p).Feedback)
    (kin : l.Kinematics) (hts : l.HeightLaws) (x : Chip) :
    siteLaw f l x := by
  intro k n C
  obtain ⟨w,_,hw⟩ := hts.site_bound C n (S.levels.isCompact n)
  filter_upwards [eventually_all.mpr (fun b => fit f.tuner (S.chassis.Ax b)),
    coarse.eventually (eventually_ge_atTop w),
    rect S.chassis x k, Festival.pitched cal hf S.chassis x,
    rect.aligned hf S.chassis x k, hf S.chassis x] with m hfit hc plays pitch align fb
  intro q s t ht hC z hbound hz j
  have cl : (z.songs t m j).Clear := fun _ =>
    ⟨kin.song_sane z ht .., (hw z hbound hz hC _ _ _).mono hc⟩
  have air := fb (f.has_soloist _ (enc.seat Classical.ofNonempty).actual)
  refine ⟨fun _ => hfit _, cl, air.resonant.toFired, air.ripe _, fun e => ?_, plays _ _ cl, fun e => ?_⟩
  · rw [← enc.agrees e]
    exact pitch _ (enc.seat e).actual _ _ cl
  · rw [← enc.agrees e]
    exact align _ (enc.seat e).actual _ _ cl

theorem station (site : ∀ x, siteLaw f l x)
    {r : Station I l y} {A : Badges} (hv : r.Valid U A)
    (strict : ∀ᶠ i in U.f, (r.s i).Strict p (fun z => (y z).order) A)
    (compact : ∀ k, ∃ ρ > 0, IsCompact ((S.chartAt k).cube ρ)) :
    stationLaw f r A U := by
  intro k n
  have each (b : Badge) (hb : b ∈ A) : ∀ᶠ i in U.f, ∀ X, r.Allows A n i X →
      ∀ j, Pass f k (r.x b) (r.joints A i X ⟨b,hb⟩ j) := by
    let C := ‖r.s0.color b.col‖ + 1
    obtain ⟨ρ,pos,cube⟩ := compact (r.x b).style
    obtain ⟨m,hm⟩ := l.tier_offset n cube
    have big := hv.flight.big b hb
    have go : Tendsto (fun i => r.micro i b) U.f radar :=
      tendsto_comap_iff.mpr big
    filter_upwards [go.eventually (site (r.x b) k m C), strict,
      (hv.s.color b hb).norm.eventually (ge_mem_nhds (lt_add_one _)),
      ((big.side_small (r.x b)).mono_right nhdsWithin_le_nhds).eventually (ge_mem_nhds pos)]
      with i pass ord hC hρ
    intro X hp
    let a := (X.pair ⟨_,Finset.mem_image_of_mem _ hb⟩).offset (X.offset b)
    have ha : a.Tier m := hm _ (hp.tier _) _ ((S.chartAt _).cube_mono hρ (hp.inside _ hb))
    exact pass (subset_closure (ord b hb)) hC (a.site _) (ha.bound _) ha.label
  filter_upwards [strict, eventually_all.mpr (fun b : A => each b b.property)] with i ord hi
  exact ⟨ord, fun X hp b => hi b X hp⟩

end Acoustic

end OAI.NumberTheory.Langlands.LatticeModifications

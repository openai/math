module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Strong
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.NarrowLit
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.MixerAPI


/-!
# Heat agency preparations
-/

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands

open scoped Ac
open Lab Bays

variable [GenericKit.{0}] [VelocityKit.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  {K : LabelKit} {A : RateAtlas K} {p : Nat.Primes}
variable {m : Micro} {B : ℝ} {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  {h : Chassis c}


open EN Real Compression _root_.Filter

variable {t : Tuner} {s : ℝ} {q : Setup A t h s}

/-- Eventual conditions for heat week. -/
structure Preflight (h : Chassis c) (t : Tuner) (s : ℝ) : Prop extends Warmup h t s where
  narrow (i) (m : Micro) : Budget m s →
    ∀ (finer : Bool) (k : ℕ), k ≤ s ^ (0.25 : ℝ) →
    ∃ (R P : Lab finiteKit) (g : Narrow.Gate t (h.Ax i) s m R P), Narrow.Works g finer k
  mixer (i) (ρ : Type) [Fintype ρ] [DecidableEq ρ]
    (hc : Fintype.card ρ ≤ cap s) (lvl : ρ → ℕ) (hl : ∀ j, lvl j ≤ s ^ (0.25 : ℝ)) :
    ∃ g : Mixer.Router (h.Ax i) t s ρ, Mixer.Works lvl g

lemma preflight [ShellAPI] [RipeAPI] [NarrowAPI] [MixerAPI] (h : Chassis c) (t : Tuner) :
    ∀ᶠ s in atTop, Preflight h t s := by
  filter_upwards [warmup h t,eventually_all.mpr (fun i => NarrowAPI.eventually t (h.Ax i)),
    eventually_all.mpr (fun i => MixerAPI.eventually (h.Ax i) t)] with s hs hn hm
  exact ⟨hs,hn,hm⟩

namespace Setup

private lemma msg_eq (q : Setup A t h s) (j : q.R.Slot) :
    Narrow.fine t _ q.m (q.hire.finer j) =
      h.msg t q.m (some (q.w.worker (q.hire.leaf j))) (q.hire.row j) := by
  simp [Narrow.fine,Chassis.msg,Chassis.kick]

  exact ⟨rfl,rfl⟩

abbrev Socket (q : Setup A t h s) (j : q.R.Slot) :=
  Panel (q.m.equip (q.R.Ax h j.1)) (q.band.label j)

/-- Choice of heater at prescribed calibration b. -/
structure Furnace (q : Setup A t h s) (b : ℝ) where
  pre : Preflight h t s
  fits : q.Fits
  socket (j : q.R.Slot) : q.Socket j
  fired (j : q.R.Slot) : Narrow.Fired (socket j) (q.level j) b (q.hire.finer j)
  spool : Spool A t h q.hire

lemma furnace (hs : Preflight h t s) (hq : q.Fits) (b : ℝ) : Nonempty (q.Furnace b) := by
  obtain ⟨z⟩ := Spool.exists_spool A t h _ hq.hire
  have st := hs.stock q.m hq.size.budget
  have hj (j) : ∃ f : q.Socket j, Narrow.Fired f (q.level j) b (q.hire.finer j) := by
    obtain ⟨R,P,g,hg⟩ := hs.narrow (q.R.summand j.1) q.m hq.size.budget (q.hire.finer j)
      (q.level j) (hq.size.level_bound j)
    refine ⟨⟨P,R,g,_⟩,st.loud.fast,hs.big,hq.size.budget,st.loud.resonant,?_,
      (hs.ripe _).2 _ (hq.size.level_bound j),(hs.ripe _).1,hs.loud.resonant,rfl,hg⟩
    rw [msg_eq]
    exact st.ripe ..
  choose socket fired using hj
  exact ⟨hs,hq,socket,fired,z⟩

abbrev cal (q : Setup A t h s) (G : Geo K) (j : q.R.Slot) :=
  Narrow.reading t (q.R.Ax h j.1) s (q.level j) (cLen (G.pull (A 1)) 1)

namespace Furnace

variable {b : ℝ} (f : q.Furnace b)

abbrev rig : Rig A t q.band q.hire :=
  ⟨q.g,f.spool,blaze q.m (cap s),fun j => (f.socket j).map (A (q.R.rate j.1))⟩

abbrev layout : q.Layout := f.rig.burner (cap s)

include f

lemma strong : q.band.Strong q.m (cap s) (body s) q.g := f.pre.toWarmup.strong f.fits

variable [SpliceAPI] [ThermalAPI] [ThermalNaturalAPI]

lemma charged [BT.AptAPI.{0}] {v : Vocalist A p C} (hv : v.Valid) (ht : v.tuner = t)
    (cal : v.Cal b) : f.rig.Charged v (cap s) (body s) where
  toValid := Band.valid f.strong hv
  tuner := ht
  total := f.fits.size.total
  leaves := f.fits.leaves
  range j := ((f.fired j).sized hv.choir).range.map
  runs hx j := by
    obtain ⟨i,z,h⟩ := (f.fired j).spark hv.choir (r:=q.R.rate j.1) cal (hx.2 j).1 (hx.2 j).2
    rw [msg_eq] at h
    exact h.runs.map (cap_pos s)

end Furnace
end Setup

namespace Preflight

variable [SpliceAPI] [ThermalAPI] [ThermalNaturalAPI]

lemma longitude (h : Preflight h t s) (hq : q.Fits)
    {G : Geo K} {Q : Choir A G p} (hv : Q.Valid)
    (j : q.R.Slot) {T} (hs : Traj.Sane T) (hb : T.Bounded (body s)) :
    |lon ((q.band.note Q j T).point 1) - q.R.rate j.1 * q.cal G j| ≤
      (q.R.rate j.1 : ℝ) / cap s ^ 5000 := by
  obtain ⟨f⟩ := Setup.furnace h hq (cLen (G.pull (A 1)) 1)
  obtain ⟨i,z,he⟩ := (f.fired j).spark hv (r:=q.R.rate j.1) rfl hs hb
  exact he.lon

end Preflight
end OAI.NumberTheory.Langlands.LatticeModifications.Rates

module
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloudYears
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Summer
public import OAI.NumberTheory.Langlands.Reservoir.River.Boat.Beacon
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.WireLaw
import OAI.NumberTheory.Langlands.Reservoir.Sonogram
import OAI.NumberTheory.Langlands.Reservoir.Sounding

/-!
Width stations (P5).

Kernel cost hazard: comparing e.g. the seed graph types at distinct widths
(via Years or PairYears) can unfold vast amount of Lamp structures with
*distinct* widths unnecessarily. Here `harbor` pins the graph at an explicit
width-*independent* definition; `dock` declares each Bedplate over that.
Comparisons to one width are cheap.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloudYears
open Supply PIT Reservoir _root_.CategoryTheory DG
open Years River
scoped instance (A : Cloud) [h : QLinear A.C] : QLinear A.center.C := h

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {A : I → Cloud}
  [∀ i, QLinear (A i).C] [Wires.ExtensionKit.{0, 0}]
  (x : CloudYears K S A) (U : UFrame I) (F : Face) (m : S.Records)

abbrev Helms := ∀ i n, ButtonPass (x.gear i n)

@[expose] def Ship : Prop := ∃ p : x.Helms, ∃ s, ∀ (w : Width), ∃ d, (x.years w).Age U p s d F m

abbrev boat : (⟨A⟩ : Reservoir.River I).Boat where grades i := x.gear i (m i)

variable [Serre.Available.{0}]

abbrev chart (w : Width) : Folio (x.boat m).M Idle F := (x.years w).tome U F m

abbrev shore : Hedge (x.boat m).M :=
  ⟨m.station U F, x.rolesSeed, x.regionSeed, .any _⟩

abbrev harbor := (x.shore U F m).grove.seeds (fun _ : Idle => True)

abbrev dock (w : Width) : Bedplate F.cone (x.harbor U F m) := (x.years w).plate U .direct F m

abbrev tack (d w : Width) : (x.dock U F m d).C ⟶ (x.dock U F m w).C :=
  (x.pair d w).widen U .direct F m

abbrev port (w : Width) := (x.dock U F m w).venue

namespace Ship
open Widen River
variable {x U F m} (h : x.Ship U F m) {d w : Width}
local notation "D" => x.dock U F m
local notation "T" => x.tack U F m
local notation "V" => x.port U F m
include h

omit [Serre.Available.{0}] in
lemma both (d w) : ∃ bt s, (x.pair d w).Both U bt s F m := by
  obtain ⟨bt, s, a⟩ := h
  exact ⟨bt, s, a d, a w⟩

lemma widening [SpanLaw] (e : d ≤ w) : (D d).Widening (D w) (d.val/w.val) (T d w) := by
  obtain ⟨_, _, b⟩ := h.both d w
  exact SpanLaw.widens (x.spans U e) b .direct

private lemma cert [WireLaw] (e : d ≤ w) (a) (f g)
    (fd : Anchor (H := x.shore U F m) (eff := fun _ : Idle => True) d a f)
    (gd : Anchor (H := x.shore U F m) (eff := fun _ : Idle => True) (w-d : ℝ) a g) :
    (D d).Certifies (D w) (d.val/w.val) f g := by
  obtain ⟨_, _, b⟩ := h.both d w
  have fit : (x.pair d w).WireFits U F m (x.slides e) (x := a) f g := sounding e fd gd
  exact WireLaw.certifies (x.regular U e) b (i := a) (p := f) (d := g) fit .direct

lemma pier [WireLaw] (e : d ≤ w) {θ} (wide : (D d).Widening (D w) (d.val/w.val) θ)
    {q : (D w).gen ⟶ (D d).gen.post θ.h} (pin : Pinned q) (a) :
    Reservoir.Pier (C := (V w).C.triCat) (D w).gen w d a (q.app a) := by
  intro f g fd gd
  exact h.cert e a f g fd gd wide pin

omit [Serre.Available.{0}] in
lemma sweet (w) : (x.years w).Sweet U F m := by
  obtain ⟨_, _, hh⟩ := h
  exact (hh w).choose_spec.sweet

variable [SummerLaw]
attribute [local instance] SummerLaw.db SummerLaw.bup SummerLaw.cast SummerLaw.canvas SummerLaw.wind SummerLaw.screen SummerLaw.ride

lemma ci : U.CI := (h.sweet ⟨1, by norm_num⟩).ci

abbrev actor (w) : Performance (V w).C ((⟨A⟩ : Reservoir.River I).thread U) :=
  (h.sweet w).actor .direct

variable [Brew] [Rollout.Tools] [Price.InitialAPI]

lemma preliminary (w) :
    Still (h.actor w) w ∧ (Wet w (V w) (h.actor w) (D w).gen →
    Flotilla w (V w) (h.actor w) (D w).gen) := by
  let := h.ci
  let : (x.chart U F m w).U.CI := h.ci
  obtain ⟨_, p⟩ := (h.sweet w).production
  apply River.Boat.flotilla (F := x.chart U F m w) p.valid ((h.sweet w).lights .direct)
    ((h.sweet w).liner_bare)
  obtain ⟨_, _, hh⟩ := h
  exact (hh w).choose_spec.scenery.regionSeed

omit [Rollout.Tools] [Price.InitialAPI] in
lemma ping [U.CI] (w) (p) :
    Ping (V w) w (h.actor w) (((h.sweet w).gauge .direct).atEye p) := by
  let := h.ci
  let : (x.chart U F m w).U.CI := h.ci
  exact Boat.beacon_ping (F := x.chart U F m w) (h.sweet w).peal (h.sweet w).amplifies
    ((h.sweet w).displays .direct) p

@[expose] def Harmonious :=
  ∀ ⦃d w⦄, d ≤ w → Sync (h.actor d) (h.actor w) (T d w).h

lemma wet_of [SpanLaw] [WireLaw] (hh : h.Harmonious) (w) :
    Wet w (V w) (h.actor w) (D w).gen := by
  intro d e a
  obtain ⟨q, pin⟩ := (h.widening e).pinned
  exact ⟨_, q.app a, h.pier e (h.widening e) pin a,
    Muffled.wide (h.preliminary d).1 (T d w).h (hh e) _⟩

omit [Price.InitialAPI] in
/-- Pointwise component of Sweep.Seeded at any live probe with a coarse phase bound. -/
lemma seeded [U.CI]
    (f : Flotilla w (V w) (h.actor w) (D w).gen)
    {k : (x.shore U F m).Oar} {a : (x.harbor U F m).Obj} {Q j r}
    (s : Fed (f.seed_sails.feed k a) Q j r)
    {p} (ha : (x.chart U F m w).roll.live a p)
    (g : River.Gauge f.bay w (((h.sweet w).gauge .direct).atEye p))
    {c} (bd : Q.Sends (effPrice U _ w) g.probe.h c) :
    (effPrice U _ w).Sends (effPrice U _ w) (s.L.h ⋙ g.probe.h) 0 := by
  let : (x.chart U F m w).U.CI := h.ci
  let t := Flotilla.log (F := x.chart U F m w) f (h.sweet w).liner_bare
    ((h.sweet w).ready .direct) p k a ha
  exact (t.dives s g.compare bd).level

end Ship
end OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloudYears

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission
open Years Supply PIT Reservoir DG

/-- Reservoir scale: width Actor compatibility on Era (= Ship). -/
class WaterLaw : Prop where
  available : Serre.Available.{0}
  extensions : Wires.ExtensionKit.{0, 0}
  brew : Brew
  summer : SummerLaw
  morita : MoritaLaw
  span : SpanLaw
  wire : WireLaw
  roll : Rollout.Tools
  prices : Price.InitialAPI
  harmonious :
    ∀ {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {A : I → Cloud}
      [∀ i, QLinear (A i).C] [Wires.ExtensionKit.{0, 0}]
      [Serre.Available.{0}] [SummerLaw]
      {x : CloudYears K S A} {U : UFrame I} {F : Face} {m : S.Records}
      (h : x.Ship U F m), h.Harmonious

namespace Water

attribute [scoped instance] WaterLaw.available WaterLaw.extensions WaterLaw.brew
  WaterLaw.summer WaterLaw.morita WaterLaw.span WaterLaw.wire WaterLaw.roll WaterLaw.prices
  SummerLaw.db SummerLaw.bup SummerLaw.cast SummerLaw.canvas SummerLaw.wind SummerLaw.screen
  SummerLaw.ride

end Water

namespace CloudYears

open scoped Water
open Years Supply PIT Reservoir DG _root_.CategoryTheory
variable [WaterLaw] {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {A : I → Cloud}
  [∀ i, QLinear (A i).C]
variable {x : CloudYears K S A} {U : UFrame I} {F : Face} {m : S.Records}
namespace Ship
open Widen River
variable (h : x.Ship U F m) {d w : Width}
local notation "D" => x.dock U F m
local notation "T" => x.tack U F m
local notation "V" => x.port U F m
include h

lemma sync (e : d ≤ w) : Sync (h.actor d) (h.actor w) (T d w).h := WaterLaw.harmonious h e

lemma wet (w) : Wet w (V w) (h.actor w) (D w).gen := h.wet_of (WaterLaw.harmonious h) w

lemma flotilla (w) : Flotilla w (V w) (h.actor w) (D w).gen :=
  (h.preliminary w).2 (h.wet w)

end Ship
end CloudYears
end OAI.NumberTheory.Langlands.LatticeModifications.Emission


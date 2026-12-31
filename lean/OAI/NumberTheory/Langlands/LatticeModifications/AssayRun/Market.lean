module

public import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.Loupe.Quote
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Race
public import OAI.NumberTheory.Langlands.LatticeModifications.TreeRootCore
public import OAI.NumberTheory.Langlands.LatticeModifications.Regulator
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedGrowth

/-!

# Year market

On an Era deck whose patch uses the regulator pricing schedule, at almost
every design, almost every year:

* The calibrated design reads the records' actual inventory.
* Tray speed comparisons name the actual speed order (and this order matches
  the asymptotic separation).
* Prices at all marker tokens and markers are the boosts and gauges as
  measured at that schedule.

See `Loupe.Quote` for the links through passive normalization and units.
For the ratios with exact conventions see Fair.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.AssayRun

open Supply Filter

namespace Loupe

variable {I Leg : Type} [Fintype Leg] {c : ClockData Leg}
    {q : Gears} {S : Script} {m : S.Record}
    {L : Loupe I} {i : I} {A : Badges} {v : ℕ → Badge}
    {s : Schedule c}

/-- Reading the record at this year. -/
structure Market (L : Loupe I) (i : I) (m : S.Record) (q : Gears) (s : Schedule c) : Prop where
  badges : m.tray.badges = L.pool
  names : m.tray.Names
  zoom : m.tray.badgeZoom = L.zoom i
  faster (x : Badge) (hx : x ∈ L.pool) (y : Badge) (hy : y ∈ L.pool)
    (h : m.tray.lags x y) : L.faster y x ∧ L.speed i x < L.speed i y
  priced (t : Token) (ht : t ∈ m.tray.kit.tokens) (kind : t.IsMark) :
    m.scale.factor t =
      q.boost c.totalDim (s.ratio t.markBadge) t.markBadge.chip (L.microscope t.markBadge i)


lemma Market.marker (p : L.Market i m q s)
    (k : Marker) (sub : k.word ⊆ m.tray.kit.tokens) (slots : k.slots = A.slots) :
    m.scale.unit k = L.gauge i q A s k.badge := by
  refine marker_of _ _ _ slots fun z hz => ?_
  rw [p.priced, ← k.badge_markBadge]
  · exact sub (Finset.mem_image_of_mem _ (slots ▸ hz : z ∈ k.slots))
  · exact ⟨_, _, rfl⟩

lemma Market.first (p : L.Market i m q s)
    (sub : A ⊆ L.pool) (mem : ∀ z ∈ A.slots, v z ∈ A.atSlot z)
    (fast : ∀ z ∈ A.slots, ∀ b ∈ A.atSlot z, b ≠ v z → m.tray.lags b (v z)) :
    L.First i A v := by
  intro z hz
  have small : A.atSlot z ⊆ L.pool := fun _ hb => sub (Badges.mem_atSlot.mp hb).1
  exact ⟨mem z hz, fun _ b n =>
    (p.faster _ (small b) _ (small (mem z hz)) (fast z hz _ b n)).2⟩

lemma Calibrated.first {f} (h : L.Calibrated f) (sub : A ⊆ L.pool) :
    ∃ v, ∀ᶠ i in L.f, L.First i A v := by
  have g := (h.on sub).flight
  choose! v hv using fun z => g.fastest (z := z)
  refine ⟨v, (eventually_all_finset _).mpr fun z hz => ?_⟩
  obtain ⟨a,b⟩ := hv z hz
  refine (Eventually.of_forall (fun _ => a)).and
    ((eventually_all_finset _).mpr fun x hx => eventually_all.mpr fun n => ?_)
  exact (b x hx n).eventually_speed_lt (g.big _ (Badges.mem_atSlot.mp a).1)
    (g.big x (Badges.mem_atSlot.mp hx).1)

end Loupe

variable {I Leg : Type} [Fintype Leg] {c : ClockData Leg}
    {S : Theme I} {U : UFrame I} {d : Deck U} {m : S.Records}

/-- Year market coverage through a deck's designs;
here for this schedule sequence. -/
def Marketable (d : Deck U) (m : S.Records) (q : Gears) (s : I → Schedule c) : Prop :=
  ∀ᶠ j in U.f, ∀ᶠ i in (design d j).f, (design d j).Market i (m i) q (s i)

lemma marketable (v : d.Valid) {a : S.Patch} (ok : a.OK d m)
    (q : Gears) (s : I → Schedule c)
    (eq : ∀ i, a.scale i = (Fuel.mk c.totalDim q).regulator (s i)) :
    Marketable d m q s := by
  filter_upwards [v.race, d.epoch.eventually_iff.mp ok.tray,
    d.epoch.eventually_iff.mp ok.scale] with j race trays prices
  let L := design d j
  have compares : ∀ᶠ i in (d.epoch.inn j).f, ∀ x ∈ L.pool, ∀ y ∈ L.pool,
      (d.tray j).lags x y → L.speed i x < L.speed i y := by
    refine (eventually_all_finset _).mpr fun x hx => (eventually_all_finset _).mpr fun y hy =>
      eventually_all.mpr fun h => ?_
    exact ((race.lags hx hy).mp h).eventually_speed_lt
      (race.flight.big y hy) (race.flight.big x hx)
  change ∀ᶠ i in (d.epoch.inn j).f, L.Market i (m i) q (s i)
  filter_upwards [compares, race.sync, trays, prices] with i faster sync t p
  change (m i).tray = _ at t
  constructor
  · rw [t, ← sync.badges]; rfl
  · exact t.symm ▸ v.tray_names i
  · rw [t]; rfl
  · intro x hx y hy h
    rw [t] at h
    have w := (sync.lags hx hy).mpr h
    exact ⟨(race.lags hx hy).mp w, faster x hx y hy w⟩
  · intro x hx mark
    rw [t] at hx
    refine (p x hx).trans ?_
    rw [eq, Fuel.regulator]
    dsimp only
    rw [ite_eq_left mark, Fuel.factor_eq]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.AssayRun

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Entry
public import OAI.NumberTheory.Langlands.LatticeModifications.Series
public import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Pass

/-!
# The exhibit counter

At a palette/scope of a bright emerald exhibit, we have **W clearance** on
any plaque in market. No dependence on mask activation, or pair appointment
choices. Thus a slate's paid opal at any geometry's Era appointment on any row,
eligible for Exchange.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

set_option autoImplicit false

open ArithmeticIntersections Arith Supply Solo Wall Moray Plaza

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  [Serre.Available.{0}]
  {W : Palace S} {D : Daylight S} {r : Reservoir} {c : Census}
  {R : Type}

open Dais Billet

theorem Dais.series_of_reader [Legation.Diplomatic W] (reader : Reader W D r c) :
    Series W D :=
  Dais.series reader.sent

variable {L : Lineup W R}

namespace Billet.Exhibit

variable {m : L.Seal} {x : Exhibit L m} {b : x.Tokens} {Y : L.Caches}
  {s : Slam.Slate S} {h : Face} {v : S.FanMap}

/-- No agenda or appointment involved: clearance as such,
so available to *any* actor on the row's horizontal wires and turn.
Also a single `o` simultaneously settling all unary subfaces at all rows. -/
theorem Emerald.settled (em : x.Emerald D r c b Y) {X}
    (trip : L.Trip h X) (bright : x.Bright h X)
    (front : v.front ⊆ x.market) :
    ∃ o : L.seat.Opals, ∀ (d) {f j K}, f ⊆ h → Cove (L.g d) K (L.t X d) f j →
      (x.salon b Y d).pantry.Clear (o := (L.donor d).out) D r K (L.t X d)
        f j v (o.visit (L.turn d)) := by
  obtain ⟨_, _, issued, _, silver⟩ := em.bills trip bright v front
  exact ⟨issued.opal, fun d _ _ _ sub cove => (silver d sub cove).punch⟩

variable [Reamp.{0}]

/-- On an emerald exhibit, one issued pulse on any in-market plaque,
available on demand at all rows and pairs of the same slate. -/
theorem Emerald.paid (em : x.Emerald D r c b Y)
    (trip : L.Trip h s.X) (bright : x.Bright h s.X)
    (front : v.front ⊆ x.market) :
    ∃ o : L.seat.Opals, ∀ (d) {e : Slam.Event s (L.g d)} {ribbon : Slam.Drop s},
      e.Safe D → ribbon.pair.face ⊆ h →
      ∀ a {I : Type} {U : UFrame I} (i : (L.topic h d e ribbon).Pad U) (R) (B : Bool),
        ((L.topic h d e ribbon).station (x.salon b Y d) a i R).Clear D r B ⟨v, o⟩ := by
  obtain ⟨o, clearance⟩ := em.settled trip bright front
  refine ⟨o, ?_⟩
  intro d e ribbon safe fits _ _ _ _ _ B
  let q := L.topic h d e ribbon
  exact clearance d (Finset.Subset.trans (q.sub_facet B) fits) (q.cove safe B)

end Billet.Exhibit

namespace Dais
variable [Reamp.{0}]

/-- Bundle for stationary entry and Exhibit.
Day context; no commitment to lineup, appointments or even level. -/
structure Fairway (W : Palace S) (D : Daylight S) (r : Reservoir) (c : Census) : Prop where
  diplomatic : Legation.Diplomatic W
  congress : Legation.Congress W
  reader : Billet.Reader W D r c
  mast : Solo.Stay.Mast W D

theorem Fairway.series (h : Fairway W D r c) : Series W D :=
  letI := h.diplomatic
  series_of_reader h.reader

end Dais

end OAI.NumberTheory.Langlands.LatticeModifications

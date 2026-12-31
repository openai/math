module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceTrip.Schedule
public import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Pomade.Comb

/-!
# Choosing the shared stamps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceTrip

open ArithmeticIntersections Arith Supply Solo TraceCharge

set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S}

open Billet Wall Filigree Moray

variable {R : Type} {L : Lineup W R}

/-- A plaque of the step prescription, with its Exhibit and tokens. -/
structure Item (m : L.Seal) where
  e : Exhibit L m
  v : S.FanMap
  p : e.Tokens

/-- Shared stamp data. -/
structure StampFamily (L : Lineup W R) where
  M : Type
  coffer (i) : Coffer (L.g i) M
  stamps : Silverware L.seat M

variable {m : L.Seal} [Serre.Available.{0}]

abbrev Item.cache (t : Item m) (i) := t.e.stockpile i

abbrev Item.salon (t : Item m) (i) := (t.e.request i).salon (t.p i) (t.cache i)

namespace ScheduleInput
variable (z : ScheduleInput L)

abbrev window : Pomade.Window := ⟨z.t.permits⟩

/-- The cove condition at a row site, for the indicated palette. -/
abbrev cove (i : R) (f : Face) : Prop :=
  Cove (z.site i).g (z.site i).K (z.site i).P.t f z.j

omit [Serre.Available] in
theorem cove_of_slots (i : R) {f : Face} (s : f.slots = {z.j}) :
    z.cove i f := by
  have h := z.ready.slateCove i (z.polish i) z.j
  exact ⟨z.ready.slateFits i (z.polish i), s, h.pins, h.belt, fun _ _ => Set.mem_range_self _⟩

/-- Stamp credentials at scheduled decks. `Dawn` here uses the shared seat,
not the site pulp (which uses a local seat). -/
structure Issued (D : Daylight S) (r : Reservoir) (c : Census)
    (f : Face) (t : Item m) (g : StampFamily L) : Prop where
  stock i : (t.salon i).Stock r
  typed : t.e.Typed t.v g.coffer
  dawn (i) (cov : z.cove i f) {d : Deck Rush.frame} (ann : z.t.Annotates d) :
    (z.pack.pulp i).Dawn D r c (t.salon i).pantry (z.site i).K f z.j t.v
      (g.coffer i) g.stamps d

theorem issue {D : Daylight S} {r : Reservoir} {c : Census}
    (service : Pomade.SalonService W D r c) (t : Item m) (good : t.e.Good)
    (front : t.v.front ⊆ t.e.market) (fund : t.e.Fundable r t.p)
    {h' : Face} {s} (taste : Pomade.Taste t.e z.window h' z.b.X s) :
    ∃ stamps, ∀ {f}, f ⊆ h' →
      z.Issued D r c f t ⟨_, Pomade.liveCoffer t.e s t.v, stamps⟩ := by
  have w := service.issue t.e z.ready good t.p fund
  obtain ⟨stamps,get⟩ := w.bills taste t.v front
  refine ⟨stamps, fun {f} hf => ⟨w.stock,Pomade.liveTyped t.e s t.v,?_⟩⟩
  intro i cov d ann
  -- Use the fields through a different ambient palette.
  have g := get i hf cov (ann d Finset.Subset.rfl)
  exact ⟨g.countable, g.cut, g.made, g.gate, g.paid, g.endowed, g.wax, g.waxOpen⟩

end ScheduleInput

end OAI.NumberTheory.Langlands.LatticeModifications.TraceTrip

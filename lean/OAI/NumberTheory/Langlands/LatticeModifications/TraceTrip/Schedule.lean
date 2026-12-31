module

public import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Lineup.Ready.Slot
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceTrip.Position
public import OAI.NumberTheory.Langlands.LatticeModifications.Legation.Ledger

/-!
# Appointments through a lineup
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceTrip

open ArithmeticIntersections Arith Supply Solo TraceCharge

set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S}

open Billet Slam Legation

variable {R : Type}

/-- Geometry and time-table input for an experiment.
The service and suits used here come from `Solo.Desk`. -/
structure ScheduleInput (L : Lineup W R) where
  ready : L.Ready
  b : Slate S
  polish (i) : Polished b L.a (L.donor i).p
  j : ℕ
  h : Face
  sub : b.G j ⊆ h
  t : Legation.Table
  serve (i) : (L.donor i).SelfService
  suit (i) : (L.donor i).Suit

namespace ScheduleInput
variable {L : Lineup W R} (z : ScheduleInput L)

def site (i : R) : Siting W :=
  ⟨_,_,_,_,_, z.ready.plainSlot i (z.polish i) z.sub (z.serve i) (z.suit i)⟩

abbrev pack := L.pack z.h z.b.X

/-- Share ordinary inputs through the chosen deck, on its inventory at palette f,
and prepare the position in every row. -/
lemma appoint [Nonempty R] {f : Face} {d : Deck Rush.frame} (planner : Planner W)
    (hyd : z.t.Hydra z.pack.row f) (ann : z.t.Annotates d) (u : d.Under z.h) :
    ∃ m, ∀ i, ∃ n, Prepared (z.site i) d n ∧ z.pack.Shares f d m i n := by
  let := z.ready.finite
  obtain ⟨a,ha⟩ := u.nonempty
  have fits := fun i =>
    z.ready.slatePack i (z.polish i) ((u.shape a ha).mono (u.sub a ha))
  obtain ⟨m,issue⟩ := planner.stamp _ _ _ _ ⟨hyd, fits⟩ ann u
  refine ⟨m, fun i => ?_⟩
  obtain ⟨n,ok,s⟩ := issue i
  exact ⟨n, ⟨u, ok⟩, s⟩

end ScheduleInput

omit [HaveSun] [GenericKit] [Wires.ExtensionKit] [VelocityKit] in
lemma single_deck {t : Legation.Table} (r : t.Rushes)
    (f : Face) (ne : f.Nonempty) :
    ∃ a : Supply.Card Rush.frame, a.shape = f ∧
      t.Annotates {a} ∧ Deck.Under {a} f ∧ Deck.Covers {a} f := by
  obtain ⟨d,n,u,c⟩ := r f ne
  obtain ⟨a,ha⟩ := u.nonempty
  have sub := Finset.singleton_subset_iff.mpr ha
  exact ⟨a, Finset.Subset.antisymm (u.sub a ha) (c a ha), n.sub sub,
    u.subset sub (Finset.singleton_nonempty _), fun b hb => c b (sub hb)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.TraceTrip

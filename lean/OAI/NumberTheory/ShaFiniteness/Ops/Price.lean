module

public import OAI.NumberTheory.ShaFiniteness.Ops.States
public import OAI.NumberTheory.ShaFiniteness.Tape.Price
public import OAI.NumberTheory.ShaFiniteness.Ops.Moves
public import OAI.NumberTheory.ShaFiniteness.Ops.Cash
public import OAI.NumberTheory.ShaFiniteness.Flags.SimpleDensity

/-!
# Defining vertical prices

A simple tuple of flags in the state lattice is charged by the history
of moves for its finite levels. At an active prime, all HN cuts are
themselves in the state lattice; this does not require finite height of
the charges. Restricting the tape HN price and compensating the shift by
the top level gives the price. We then use continuous extension from
simple tuples (justified by the cash law later).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.FS
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits

variable {D : Script} [TapeTheory] (S : FS D)

/-- An active history on the state lattice. -/
structure Stored (B : S.tape.Hist) : Prop where
  active : B.Active
  on_states : B.On (· ∈ S.states)

lemma stored_nil : S.Stored [] := ⟨History.at_nil _, History.on_nil _⟩

namespace Stored
variable {S} {A B : S.tape.Hist}

lemma append (h : S.Stored A) (k : S.Stored B) : S.Stored (A ++ B) :=
  ⟨(History.at_append ..).mpr ⟨h.active, k.active⟩,
    (History.on_append ..).mpr ⟨h.on_states, k.on_states⟩⟩

lemma good (h : S.Stored B) : B.On S.Good :=
  h.on_states.imp fun X hx => S.good ⟨X,hx⟩

lemma inv (h : S.Stored B) : B.On S.tape.Sp :=
  h.on_states.imp fun X hx => S.inv ⟨X,hx⟩

lemma nice_hn (h : S.Stored B) (w) : S.Nice (S.tape.hn B w) :=
  ⟨⟨S.tie.good_hn h.active h.good _, ((S.tape.delay_good B).opt_leader w).1⟩,
    S.tape.sp_hn h.inv w⟩

lemma lives [FlagTheory.{1}] (h : S.Stored B) :
    Lives S.states (S.tape.price B) := by
  intro t
  rw [S.tape.cut_price]
  exact (h.nice_hn _).mem_states

end Stored

variable [FlagTheory.{1}]

open Classical in
def quoteFlag (B : S.tape.Hist) : S.State :=
  if h : S.Stored B then h.lives.restrict else 0

lemma Stored.raw_quoteFlag {S : FS D} {B} (h : S.Stored B) :
    S.rawFlag (S.quoteFlag B) = S.tape.price B := by
  rw [quoteFlag, dite_eq_left h]
  exact h.lives.pushSub_restrict

variable {p : Nat.Primes}

def charges (g : Levels) (Q : VPlace D.K p → S.State) : S.tape.Hist :=
  (g.moves Q).instCut (Subtype.val : S.states → _)

/-- Price via a specific grid. -/
def gridPrice (g : Levels) (Q : VPlace D.K p → S.State) : S.State :=
  shift (S.quoteFlag (S.charges g Q)) g.hi

open Classical in
def simplePrice (Q : VPlace D.K p → S.State) : S.State :=
  if h : ∃ g : Levels, ∀ v, g.Supports (Q v)
  then S.gridPrice h.choose Q else 0

/-- Price on all flags in the state space. -/
def price : (VPlace D.K p → S.State) → S.State :=
  Ops.cashExtend dense_simple S.simplePrice

variable (g : Levels) (Q : VPlace D.K p → S.State)

@[simp]
lemma on_charges (P : S.tape.Cut → Prop) :
    (S.charges g Q).On P ↔ ∀ v (i : Fin g.n), P (cut (Q v) (g i.succ) : S.states).val := by
  rw [charges, History.on_instCut]
  exact g.on_moves Q (fun x => P (x : S.states).val)

lemma charges_eq :
    S.charges g Q = g.rounds fun v i => (cut (Q v) (g i.succ) : S.states).val :=
  g.instCut_moves Q (Subtype.val : S.states → _)

lemma charges_at : (S.charges g Q).At (fun v => v.1 = p) := by
  rw [charges, History.at_instCut]
  exact g.moves_at Q

lemma cost_charges : (S.charges g Q).cost = g.hi - g.lo := by
  rw [charges, History.cost_instCut, Levels.cost_moves]

lemma stored_charges (hp : Unram D.K p) : S.Stored (S.charges g Q) where
  active := (S.charges_at g Q).imp fun v hv => by rw [hv]; exact hp
  on_states := (S.on_charges ..).mpr fun _ _ => Subtype.property _

lemma raw_gridPrice (hp : Unram D.K p) :
    S.rawFlag (S.gridPrice g Q) = shift (S.tape.price (S.charges g Q)) g.hi := by
  rw [← (S.stored_charges g Q hp).raw_quoteFlag]
  exact S.states.embed.toPush.push_shift ..

end OAI.NumberTheory.ShaFiniteness.FS

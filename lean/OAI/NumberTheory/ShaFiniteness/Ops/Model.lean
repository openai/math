module

public import OAI.NumberTheory.ShaFiniteness.FS.Tie
public import OAI.NumberTheory.ShaFiniteness.Tape.Motion
public import OAI.NumberTheory.ShaFiniteness.Flags.MeterMap

/-!
# Model: a folded square with a meter

For operations, use as states the flags on the rank completion of the
spectator-invariant, finite-height, good cuts of the register. In a model
we have a meter in that state space with cheap levels. We may also use the
meter in the full register.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR

namespace FS

variable {D : Script} [TapeTheory]

variable (S : FS D)

structure Nice (X : S.tape.Cut) : Prop extends S.Fine X where
  inv : S.tape.Sp X

/-- Generated gate-stable complete sublattice (will equal metric closure). -/
def states : CompleteSublattice S.tape.Cut :=
  sInf {L | (∀ ⦃X⦄, S.Nice X → X ∈ L) ∧ (∀ g ⦃X⦄, X ∈ L → S.tape.motion g X ∈ L)}

lemma states_le {L : CompleteSublattice S.tape.Cut}
    (h : ∀ ⦃X⦄, S.Nice X → X ∈ L) (k : ∀ g ⦃X⦄, X ∈ L → S.tape.motion g X ∈ L) :
    S.states ≤ L :=
  sInf_le ⟨h,k⟩

lemma Nice.mem_states {S : FS D} {X} (h : S.Nice X) : X ∈ S.states :=
  CompleteSublattice.Family.mem_sInf.mpr fun _ hL => hL.1 h

lemma stable_states (g) {X} (h : X ∈ S.states) : S.tape.motion g X ∈ S.states :=
  CompleteSublattice.Family.mem_sInf.mpr fun L hL =>
    hL.2 g (CompleteSublattice.Family.mem_sInf.mp h L hL)

def motion : GateAction S.states := S.tape.motion.restrict S.states S.stable_states

lemma coe_motion (g) (X : S.states) : ↑(S.motion g X) = S.tape.motion g X := rfl

def realize (s : S.menu) (X : S.states) : (S.slot s).obj.Cut := S.view s X

def Cheap (X : S.states) : Prop := S.tape.Cheap X

lemma total_states : total S.states = 1 := S.tape.total_cut

variable [FlagTheory.{1}]

abbrev State := F S.states

lemma rate_state : rate S.State = 1 := (rate_F S.states).trans S.total_states

def rawFlag (x : S.State) : F S.tape.Cut := push (Subtype.val : S.states → _) x

lemma cut_rawFlag (x : S.State) (t) :
    cut (S.rawFlag x) t = (cut x t : S.states).val :=
  S.states.embed.toPush.cut_push ..

end FS

/-- A folded square with meter. -/
structure Model (D : Script) [TapeTheory] [FlagTheory.{1}] extends FS D where
  meter : Meter toFS.State
  action : meter.action = toFS.motion
  cheap_dial (a t) : toFS.Cheap (cut (meter.dial a) t)

/-- Models including a requested menu. -/
abbrev Requested (D : Script) [TapeTheory] [FlagTheory.{1}] (M : Menu) :=
  {S : Model D // M ≤ S.menu}

namespace Model

variable {D : Script} [TapeTheory] [FlagTheory.{1}] (S : Model D)

lemma coe_action (g) (X : S.states) :
    (S.meter.action g X : S.states).val = S.tape.motion g X := by
  rw [S.action]
  rfl

def raw : Meter (F S.tape.Cut) :=
  S.meter.map S.tape.motion S.states.embed S.coe_action

lemma action_raw : S.raw.action = S.tape.motion := rfl

lemma dial_raw (a) : S.raw.dial a = S.rawFlag (S.meter.dial a) := rfl

lemma eval_raw (z) : S.raw.eval z = S.rawFlag (S.meter.eval z) :=
  S.meter.eval_map ..

lemma read_raw {α : Type*} (r : TapeBits → α) :
    S.raw.read r = S.rawFlag (S.meter.read r) :=
  S.meter.read_map ..

lemma tensor_raw (h : S.meter.Tensor) : S.raw.Tensor :=
  S.meter.tensor_map _ _ _ h

end Model
end OAI.NumberTheory.ShaFiniteness

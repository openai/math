module

public import OAI.NumberTheory.ShaFiniteness.Op.Space
public import OAI.NumberTheory.ShaFiniteness.Initial.Invite
public import OAI.NumberTheory.ShaFiniteness.Ops.Model
public import OAI.NumberTheory.ShaFiniteness.Fee.Value
public import OAI.NumberTheory.ShaFiniteness.Gauge.Ramp

/-!
# Top-level initial model theorem contract

The starting square offers all slots and has the opening fee estimates.
-/

public section

namespace OAI.NumberTheory.ShaFiniteness

class InitialTheory [TapeTheory] [FlagTheory.{1}] : Prop where
  start : ∃ C : ℝ, 1 ≤ C ∧ ∀ (D : Script), Init.Invites D → Room D.S D.n →
    ∃ S : Model D, S.menu = ⊤ ∧ Opening C D S.fee

end OAI.NumberTheory.ShaFiniteness

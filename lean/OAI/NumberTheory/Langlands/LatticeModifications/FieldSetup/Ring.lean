module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Maple
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger.Call

/-!
# Rigged calls

Law to pass from a window of a CM pose at the rigged label
to a literal ledger call. Target all S.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {J I : Type}

def Scope.Rigging.Contact (r : l.Rigging J I) (M : S.Maple J)
    (i : I) (s : Bool) (t : J → Cyc.K p) (z : S.Timbre p) : Prop :=
  ∀ j, Associated (z (.inl j)).α ((M.ink 1).equation (r.stop i s) t j)

def RingLaw (S : FieldSetup F) : Prop :=
  ∀ {p : Nat.Primes} {l : S.Scope p} {J I : Type} {r : l.Rigging J I}
    {M : S.Maple J} {i : I} {s t z B h},
    M.OK → r.Reads M i → r.Contact M i s t z →
    S.Writable B h → p ∉ B →
    ∀ (hr : r.nest.Ready) A, ∃ j : l.J,
      (M.ink h).Call (r.stop i s) t (r.nest.cue z)
        ((r.nest.pose hr z A (r.label M i h)).window (1,j,1))

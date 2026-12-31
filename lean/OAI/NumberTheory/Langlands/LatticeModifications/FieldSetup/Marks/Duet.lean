module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Plate.Coupling
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Tiara
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Marks.Song

/-!
# Paired receipt

The condition on the two plates at the distinguished docks in the
tiara for a given buckle (active band). Request receipts also for
the two extra marks. The banks at which to read these are part of the
coupling. Physical units.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Marks

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}
    {a : S.QuakeShape} {b : ℕ}

def Duet (D : ℕ) (X Y : l.Plate a false)
    (t : S.clock.Color) (j : a.Buckle)
    (low high cost : ℝ) (sig : (twin a).Song b)
    (f : (twin a).Atom → ℝ) : Prop :=
  ∃ v w, X.Coupling Y t j.1 j.2 v w cost low high ∧
    S.Receipt D low v (sig (away j false)) (f (away j false)) ∧
    S.Receipt D low w (sig (away j true)) (f (away j true))

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Marks

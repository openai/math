module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Combine
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajSpec
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Height
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajHorizon

/-!
# Pose in a bank at an arbitrary phase
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Matrix

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)

abbrev spec : Option S.clock.Aux → BankSpec :=
  BankSpec.summand S.n S.Emb S.aux.dim

abbrev Bank (b) := (S.spec b).Bank

def rack : ∀ b, (S.spec b).shelf (S.Idx b)
  | none => S.shelf
  | some _ => Shelf.one _

variable {S} {p : Nat.Primes}
local notation "R" => FrameC p

def Coil.amplitude (d : S.Dial) (z : S.clock.Panel → Rˣ) :
    Option S.clock.Aux → ℝ → Rˣ
  | none => Coil.main d z
  | some i => Coil.aux d z i

namespace Scope

def splitBasis (l : S.Scope p) : ∀ b, Fr p (S.Idx b)
  | none => l.Bf
  | some _ => 1

namespace Plate

variable {l : S.Scope p} {a : S.QuakeShape} {s : Bool}
  (X : l.Plate a s) (d : S.Dial)

/-- Split read state. -/
def frame : {b : Option S.clock.Aux} → a.Horizon s b → S.Bank b R
  | none, w =>
    let i := (a.profile s).reading w
    S.loadRows (X.vertex i.1, X.vertex i.2)
  | some i, w => fun _ _ =>
    if (a.profile s).active i w then MGL.contragredient (X.aux i) else 1

variable {b : Option S.clock.Aux}

/-- Raw pose with **split columns**. Left factor carries reference, scalar and
basis change. -/
def stage (t : ℝ) (z : S.Bank b R) : Fr p (S.Idx b) :=
  Fr.rat (X.ref b) *
    GeneralLinearGroup.scalar _ (Coil.amplitude d X.z b t) *
    (l.splitBasis b)⁻¹ * (S.rack b).fill z

/-- Unsplit. -/
def pose (t : ℝ) (z : S.Bank b R) : Fr p (S.Idx b) :=
  X.stage d t z * l.splitBasis b

/-- Phase-shifted pose. -/
def take (t : ℝ) (k : ℤ) (z : S.Bank b R) : Fr p (S.Idx b) :=
  Coil.twist p k (X.pose d t z)

end Plate
end Scope
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

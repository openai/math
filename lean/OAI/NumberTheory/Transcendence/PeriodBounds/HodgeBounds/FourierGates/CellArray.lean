module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Fill
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ArrayCertificate
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.FourierAction
public import OAI.NumberTheory.Transcendence.Schanuel.Window.Frame

/-!
# Two-level Fourier arrays at cell level
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

open OAI.NumberTheory.Transcendence.Schanuel Presentation Batch ShiftedLattice Circuit Window Matrix
open scoped Kronecker

variable {ι : Type} {W : Env ι} [Sound] [HasCellAction]
variable {n : ι → ℕ} [∀ i, NeZero (n i)] {d : ℕ} [NeZero d]
variable {X : ThermalReg W.thermalScale}

abbrev ringReg (ι : Type) (d : ℕ) [NeZero d] := rack (fun _ : ι => d)
abbrev ringP {w : ThermalScale ι} (d : ℕ) [NeZero d] : ThermalReg w := rackP (fun _ => d)

def turn (y : Cell W (rackP n ◇ X)) := run (dftGate _ ⨷ idG) y

def unturn (y : Cell W (rackP n ◇ X)) := run (invG (dftGate _ ⨷ idG)) y

/-- After turning the outer modes back, it's an array in rows,
the entries themselves branch arrays; the intermediate arrays are in
the good class. -/
def Fan
    (ok : Cell W (ringP d ◇ X) → Prop)
    (f : Index (rack n) → Index (ringReg ι d) → Cell W X)
    (y : Cell W (rackP n ◇ ringP d ◇ X)) : Prop :=
  ∃ g : Index (rack n) → Cell W (ringP d ◇ X), (∀ l, DigitRing (ringReg ι d) (f l) (g l) ∧ ok (g l)) ∧
    DigitRing (rack n) g (unturn y)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

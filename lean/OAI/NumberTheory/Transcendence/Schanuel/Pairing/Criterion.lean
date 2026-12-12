module

public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Disk
public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.DiskCriterion
public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.CoreStates
public import OAI.NumberTheory.Transcendence.Schanuel.ModeTests.RowAgreement

/-!
# Detection in calibration

This assertion packages arithmetic detection of disk centers for the calibration
system and engines.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing

open Calibration Presentation Circuit GHZ

/-- Family of thermal systems supplied by the template. -/
abbrev canonical [Sound] [HasCellAction] [Stabilize.{1, 1}] [Disk.HasSystem]
    {p : Plan} (f : SelectedScales p) (T : ∀ i s, System (f.env i s)) : StateFamily f :=
  fun i s => (T i s).motor

def ClosedPairs.Universal : Prop :=
  ∀ [Sound] [HasCellAction] [Stabilize.{1, 1}] [Disk.HasSystem]
    (p : Plan) (f : SelectedScales p), f.Focus → ModeTests.Matched f →
  ∀ (T : ∀ i s, System (f.env i s)) (w : Waist p),
    ∃ H : ClosedPairs f w (canonical f T), H.Detect

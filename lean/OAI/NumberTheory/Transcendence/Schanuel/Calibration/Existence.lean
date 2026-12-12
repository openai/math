module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalSystem.Calibration
public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.DiskCriterion

/-!
# CalibrationExists Calibration Theorem

We can choose thermal systems in each packet admitting arithmetic
calibration, in the form of detection bounds for W-disk families
whose two-circle samples admit arithmetic constructions.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Schanuel.Calibration

open Places Pairing

def CalibrationExists : Prop :=
  ∃ good : Law → Prop, Adjustable good ∧
  ∀ p : Plan, (∀ n, good (p.μ n)) →
  ∃ (f : SelectedScales p) (E : StateFamily f),
    f.Focus ∧
    (∀ i s, Nonempty (E i s).Kit) ∧
    ∀ w : Waist p, ∃ H : ClosedPairs f w E, H.Detect

end OAI.NumberTheory.Transcendence.Schanuel.Calibration

module

public import OAI.Yamabe.CountTransfer.Matching
public import OAI.Yamabe.CountTransfer.Holonomy
public import OAI.Yamabe.CountTransfer.PolarizedMatching
public import OAI.Yamabe.Fredholm.SignedCount
public import OAI.Yamabe.Fredholm.ClosedEquations

/-!
For a fixed exterior sector, signed marked counts at the new slope are multiples of the
calibrated count. The multiplier is the chamber coefficient of the axial label.
-/

namespace OAI

@[expose] public section
noncomputable section

namespace Yamabe.CountTransfer

open Yamabe.Manifolds Yamabe.Monopole Yamabe.TorusCap Yamabe.Clutching
open Yamabe.TorusCap.Marking
open Yamabe.TorusCap.Chambers Yamabe.Polarization
open Yamabe.Index.GaugeSign (SymbolAction)

/-- Closed marked absolute count (if defined): select solutions passing
the lifted-holonomy marking; restrict to gauges nullhomotopic on the cap. -/
def markedCount (s : CountTransfer) (p : FillingSide) (t : TorusAngles)
    (B : Bundle (s.filling p) SpinGaugeGroup)
    (v : DiskBundle → SpinGaugeGroup) : Option ℕ :=
  Fredholm.count? (s.equation p) B (gaugeSubgroup (s.glue p).right v)
    (marked (s.slope p) t (s.glue p).right B v (fun _ => True))

/-- Signed marked count with the given complex structure data; 0
if undefined. -/
def signedMarkedCount (s : CountTransfer) (p : FillingSide) (t : TorusAngles)
    (B : Bundle (s.filling p) SpinGaugeGroup)
    (v : DiskBundle → SpinGaugeGroup) (P : s.filling p → SymbolAction) : ℤ :=
  Fredholm.signedCount (s.equation p) B (gaugeSubgroup (s.glue p).right v)
    (marked (s.slope p) t (s.glue p).right B v (fun _ => True)) P

/-- Summary of the surgery comparison.

In each fixed exterior sector:
* At our labels, the absolute counts are given by one function. Its
  values coincide between the active calibration label and its counterpart.
* For the signed statement, fix complex structure data exteriorly.
  If all other calibration-slope labels give zeros (or undefined), we get:
  there is a signing of the active calibration value (zero if undefined)
  that gives signed counts on the new slope via the coefficient rule —
  for any compatible complex structure data. -/
def SectorLaw (s : CountTransfer) : Prop :=
  ∀ e, s.Sector e → ∃ d : TorusAngles → Option ℕ,
    d (activeNew s.index) = d active₂ ∧
    (∀ p, ∀ t ∈ (s.slope p).labels, ∀ B v,
      s.Mark p B v → s.AdmitsMatching p t e B v → s.markedCount p t B v = d t) ∧
    ∀ exteriorPolarization, StandardOnSeam s.exteriorCollar e exteriorPolarization →
      (∀ t ∈ labels₂, t ≠ active₂ → (d t).getD 0 = 0) →
      ∃ z : ℤ, z.natAbs = (d active₂).getD 0 ∧
        ∀ t ∈ (s.slope .new).labels, ∀ B v P,
          s.Mark .new B v → s.PolarizedMatching .new t e B v exteriorPolarization P →
          s.signedMarkedCount .new t B v P = (degreeCoefficient t : ℤ) * z

end Yamabe.CountTransfer

end

end

end OAI

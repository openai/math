module

public import OAI.Yamabe.CountTransfer.Sectors
public import OAI.Yamabe.TorusCap.SlopeLabels
public import OAI.Yamabe.TorusCap.DiskBundle.SpinCollar

/-!
# Fitting sectors

For a root t, the reference cap structure is equipped with its own tube
framing. Gluing an exterior sector now yields a marked (actual) closed
combined structure. These definitions say the bundles glue as claimed,
compatible with rotation data; not themselves imposing a charge condition.
-/

namespace OAI

@[expose] public section
noncomputable section

namespace Yamabe.CountTransfer

open Yamabe.Manifolds Yamabe.Monopole Yamabe.TorusCap Yamabe.Clutching

variable (s : CountTransfer) (p : FillingSide) (t : TorusAngles) (e : FramedBundle s.exterior Tor3 SpinGaugeGroup)
  (B : Bundle (s.filling p) SpinGaugeGroup) (v : DiskBundle → SpinGaugeGroup)

/-- The bundle gluing data determined by a witness: exterior identification
`u` plus framing `fr` of the two-sided collar. -/
abbrev bundleGluing (u : s.exterior → SpinGaugeGroup) (fr : ℝ × Tor3 → SpinGaugeGroup) :
    BundleGluing s.exterior DiskBundle (s.filling p) Tor3 SpinGaugeGroup :=
  ⟨e, DiskBundle.framedSpinBundle (s.slope p) t, ⟨B, fr⟩, u, v⟩

/-- Validity of a witness. -/
abbrev Matching (u : s.exterior → SpinGaugeGroup) (fr : ℝ × Tor3 → SpinGaugeGroup) : Prop :=
  MarkedFillings.FillingBundle (s.glue p) (s.rotationGluing p) (s.bundleGluing p t e B v u fr)

/-- Gluing exterior to root cap gives the closed datum. -/
def AdmitsMatching : Prop :=
  ∃ u fr, s.Matching p t e B v u fr

end Yamabe.CountTransfer

end

end

end OAI

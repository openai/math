module

public import OAI.Yamabe.Polarization.GluingData
public import OAI.Yamabe.CountTransfer.Matching

/-!
Compatibility of a sector identification with polarizations on the exterior, cap and closed
filling.
-/

namespace OAI

@[expose] public section

namespace Yamabe.CountTransfer

open Manifolds Monopole TorusCap Polarization Index.GaugeSign

/-- The given marking data fit the cap reference and exterior, with polarizations
also matched by the gluing data. Forgetting polarization gives an ordinary fit
(`PolarizedMatching.matching`). As for `AdmitsMatching`, validity assumptions on sectors or markings
(e.g., charge) are separate. -/
def PolarizedMatching (s : CountTransfer) (p : FillingSide) (t : TorusAngles)
    (e : FramedBundle s.exterior Tor3 SpinGaugeGroup)
    (B : Bundle (s.filling p) SpinGaugeGroup) (v : DiskBundle → SpinGaugeGroup)
    (exteriorPolarization : s.exterior → SymbolAction) (P : s.filling p → SymbolAction) : Prop :=
  ∃ u fr, s.Matching p t e B v u fr ∧
    CompatibleOnGluing (s.glue p) (s.bundleGluing p t e B v u fr) exteriorPolarization (fun _ => reference) P

theorem PolarizedMatching.matching {s : CountTransfer} {p : FillingSide} {t e B v exteriorPolarization P}
    (h : s.PolarizedMatching p t e B v exteriorPolarization P) : s.AdmitsMatching p t e B v := by
  obtain ⟨_, _, hf, _⟩ := h
  exact ⟨_, _, hf⟩

end Yamabe.CountTransfer

end

end OAI

module

public import OAI.Yamabe.CountTransfer.Compatibility
public import OAI.Yamabe.CountTransfer.Matching
import OAI.Yamabe.CountTransfer.Charge
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Clutching.SeamBijection
import OAI.Yamabe.TorusCap.DiskBundle.SpinCollarIdentities
import OAI.Yamabe.Localization.ModelCharge
import OAI.Yamabe.TorusCap.Slope.SlopeRoots

namespace OAI

/-!
# Filling at root labels

Specialize the filling and charge APIs to a stage. At every label
of interest, fitting gives a correspondence

* relative sectors (compatible frame and exterior bundle at target)
* ↔ marked closed bundles at target.

Here we state the correspondence properties needed to single out
the active class.
-/

set_option autoImplicit false

namespace Yamabe.CountTransfer.SectorSum

open Yamabe.Manifolds Yamabe.Monopole Yamabe.TorusCap Yamabe.Clutching

variable {s : CountTransfer} {p : Slope} {t : TorusAngles}

private theorem fits_iff {e B v} :
    s.AdmitsMatching p t e B v ↔
    MarkedFillings.Fits (s.glue p) (s.rotationGluing p) (DiskBundle.framedSpinBundle p t) e B v := by
  constructor
  · rintro ⟨u, fr, hf⟩
    exact ⟨s.bundleGluing p t e B v u fr, hf, rfl, rfl, rfl, rfl⟩
  · rintro ⟨w, hw, he, hc, hb, hv⟩
    have eq : s.bundleGluing p t e B v w.identifyLeft w.whole.frame = w := by
      rw [bundleGluing, ← he, ← hc, ← hb, ← hv]
    exact ⟨w.identifyLeft, w.whole.frame, by unfold Matching; rw [eq]; exact hw⟩

public theorem setup (h : s.Compatible) (ht : t ∈ p.labels) :
    MarkedFillings.GluingData (s.glue p) (s.rotationGluing p) (DiskBundle.framedSpinBundle p t) := by
  refine ⟨h.glue p, h.rotation_gluing p, ?_, rfl⟩
  rw [h.right_collar p]
  have hr := Slope.root_labels ht
  exact ⟨DiskBundle.ok_B hr, DiskBundle.push_B_rot _ _⟩

private theorem fitted_charge (h : s.Compatible) (ht : t ∈ p.labels) {e B v}
    (hf : MarkedFillings.Fits (s.glue p) (s.rotationGluing p) (DiskBundle.framedSpinBundle p t) e B v) :
    charge (s.orientation p) B.adjointGaugeBundle = MarkedFillings.relativeCharge s.exteriorCollar s.exteriorOrientation threeTorusOrientation e := by
  rw [h.add_charge hf, Localization.Seam.ChernWeil.relativeCharge_zero ht, add_zero]

public theorem _root_.OAI.Yamabe.CountTransfer.Compatible.fill (h : s.Compatible) {e}
    (he : s.Sector e) (ht : t ∈ p.labels) :
    ∃ B v, s.Mark p B v ∧ s.AdmitsMatching p t e B v := by
  have he' : MarkedFillings.SectorBundle (s.glue p).leftTube s.exteriorBundle e := by
    rw [h.left_collar p]; exact he.toSectorBundle
  have hs := setup h ht
  obtain ⟨B, v, hf⟩ := hs.fill he'
  exact ⟨B, v, ⟨hf.closedOK, (fitted_charge h ht hf).trans he.charge,
    hf.isMark hs⟩, fits_iff.mpr hf⟩

public theorem _root_.OAI.Yamabe.CountTransfer.Compatible.unfill (h : s.Compatible) {B v}
    (hm : s.Mark p B v) (ht : t ∈ p.labels) :
    ∃ e, s.Sector e ∧ s.AdmitsMatching p t e B v := by
  obtain ⟨e, hf⟩ := (setup h ht).unfill hm.toClosedBundle hm.isMark
  have he := hf.sectorOK
  rw [h.left_collar p] at he
  exact ⟨e, ⟨he, (fitted_charge h ht hf).symm.trans hm.charge⟩, fits_iff.mpr hf⟩

public theorem _root_.OAI.Yamabe.CountTransfer.Compatible.same_iff (h : s.Compatible)
    (ht : t ∈ p.labels) {e B v e' B' v'}
    (hf : s.AdmitsMatching p t e B v) (hf' : s.AdmitsMatching p t e' B' v') :
    MarkedFillings.EquivalentMarkings (s.glue p).right B v B' v' ↔ MarkedFillings.EquivalentSectors s.exteriorCollar e e' := by
  rw [← h.left_collar p]
  exact (setup h ht).same_iff (fits_iff.mp hf) (fits_iff.mp hf')

end Yamabe.CountTransfer.SectorSum

end OAI

namespace OAI

public section

set_option autoImplicit false

namespace Yamabe.CountTransfer

open Yamabe.Manifolds Yamabe.Monopole Yamabe.TorusCap Yamabe.Clutching

variable {s : CountTransfer} {p : Slope} {t : TorusAngles}

theorem Compatible.setup (h : s.Compatible) (ht : t ∈ p.labels) :
    MarkedFillings.GluingData (s.glue p) (s.rotationGluing p) (DiskBundle.framedSpinBundle p t) :=
  SectorSum.setup h ht

end Yamabe.CountTransfer

end

end OAI

module

public import OAI.Yamabe.PairedFillings.TorusBoundary
public import OAI.Yamabe.Manifolds.FramedBundle.Collar
public import OAI.Yamabe.Monopole.Equation
public import OAI.Yamabe.Monopole.ConfigurationFiber
public import OAI.Yamabe.Monopole.GaugeQuotients
public import OAI.Yamabe.TorusCap.DiskBundle.SpinFrame

/-! The framed bundles and monopole equations on the two fillings. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
namespace OAI.Yamabe

open Manifolds TorusCap Monopole

/-- The gauges identify the restrictions of the framed rotation bundles with the
exterior bundle and the standard cap bundle. The clamp functional bounds
solutions of the exterior boundary problem along the branch. -/
structure CountTransfer extends PairedFillings where
  exteriorBundle : FramedBundle exterior Tor3 SO4
  rotationBundle : ∀ p, FramedBundle (filling p) Tor3 SO4
  exteriorGauge : ∀ _p : FillingSide, exterior → SO4
  capGauge : ∀ _p : FillingSide, DiskBundle → SO4
  exteriorEquation : Equation exterior
  equation : ∀ p, Equation (filling p)
  clamp : Bundle exterior SpinGaugeGroup → Configuration exterior → ℝ

/-- Rotation bundle gluing data. -/
abbrev CountTransfer.rotationGluing (s : CountTransfer) (p : FillingSide) :
    BundleGluing s.exterior DiskBundle (s.filling p) Tor3 SO4 :=
  ⟨s.exteriorBundle, DiskBundle.framedTangentBundle (s.slope p), s.rotationBundle p,
    s.exteriorGauge p, s.capGauge p⟩

/-- Data of a CountTransfer over given PairedFillings. -/
structure CountTransfer.BundleData (a : PairedFillings) where
  exteriorBundle : FramedBundle a.exterior Tor3 SO4
  rotationBundle : ∀ p, FramedBundle (a.filling p) Tor3 SO4
  exteriorGauge : ∀ _p : FillingSide, a.exterior → SO4
  capGauge : ∀ _p : FillingSide, DiskBundle → SO4
  exteriorEquation : Equation a.exterior
  equation : ∀ p, Equation (a.filling p)
  clamp : Bundle a.exterior SpinGaugeGroup → Configuration a.exterior → ℝ

/-- Assemble the CountTransfer over given PairedFillings. -/
abbrev CountTransfer.BundleData.countTransfer {a : PairedFillings}
    (f : CountTransfer.BundleData a) : CountTransfer :=
  ⟨a, f.exteriorBundle, f.rotationBundle, f.exteriorGauge, f.capGauge,
    f.exteriorEquation, f.equation, f.clamp⟩

end OAI.Yamabe

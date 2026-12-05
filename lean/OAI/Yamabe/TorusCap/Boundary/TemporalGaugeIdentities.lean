module

public import OAI.Yamabe.TorusCap.Boundary.TemporalGaugeData
public import OAI.Yamabe.Manifolds.Bundle.SmoothConvergence
public import OAI.Yamabe.Manifolds.MeasuredManifold
import OAI.Yamabe.Manifolds.Bundle.CollarConvergence
import OAI.Yamabe.Manifolds.ChartCalculus
import OAI.Yamabe.TorusCap.Boundary.TemporalGaugeTube
import OAI.Yamabe.TorusCap.Boundary.TemporalGaugeFlat
import OAI.Yamabe.TorusCap.Boundary.TemporalGaugeLimits

namespace OAI

/-! Trace bound, locality, invariance and convergence for temporal size. -/

public section
set_option autoImplicit false
set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances

namespace Yamabe.TorusCap.Boundary.TemporalGauge
open Construction

open Manifolds Monopole Collar Set Filter Topology

theorem size_congr {side : Side} {θ : TorusAngles} {z z' : Configuration Cyl}
    (h : EqOn z z' (slab side)) :
    size side θ z = size side θ z' :=
  size_local h θ

venues X E

variable {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup}

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
theorem trace_le (ht : t.Regular) (hw : 1/8 < t.width) (hB : B.Compatible t)
    {z : Configuration X} (hz : ∀ x ∈ core t, B.bundle.SmoothConfigAt 6 z x) (θ : TorusAngles) (y : Tor3) :
    ‖configurationPointwiseTrace t B z y - flatReference θ‖ ≤ tubeSize t B θ z :=
  trace_le_size (cut_regular ht hw hB hz) θ y

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
theorem tubeSize_eq_zero (ht : t.Regular) (hw : 1/8 < t.width) (hB : B.Compatible t)
    {z : Configuration X} {θ : TorusAngles}
    (hz : ∀ x ∈ core t, B.bundle.SmoothConfigAt 6 z x)
    (hv : ∀ x ∈ core t, z.v x = 0)
    (hflat : ∀ x ∈ core t, B.bundle.adjointGaugeBundle.curvature z.A x = 0)
    (htrace : ∀ y, configurationPointwiseTrace t B z y = flatReference θ) :
    tubeSize t B θ z = 0 :=
  size_zero (cut_regular ht hw hB hz) (cut_v_zero hv)
    (cut_flat ht hw hB hz hflat) htrace

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
theorem tubeSize_dir (ht : t.Regular) (hw : 1/8 < t.width) (hB : B.Compatible t)
    {U : Set X} (hU : IsOpen U) (hcore : core t ⊆ U)
    {z : Configuration X} (hz : ∀ x ∈ core t, B.bundle.SmoothConfigAt 6 z x)
    {g : X → SpinGaugeGroup} (hg : B.bundle.GaugeOn B.bundle 7 g U)
    (hdir : ∀ y, g (t.centralSlice y) = 1)
    (θ : TorusAngles) :
    tubeSize t B θ (B.bundle.act B.bundle g z) = tubeSize t B θ z := by
  refine (via_cut ht hw hB hU hcore hz hg).size_eq_of_start θ ?_
  intro y
  have he : g (t (0,y)) = 1 := hdir y
  simp [gaugeLocal, he]

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ E] in
theorem tendsto_tubeSize (ht : t.Regular) (hw : 1/8 < t.width) (hB : B.Compatible t)
    {U : Set X} (hU : IsOpen U) (hcore : core t ⊆ U)
    {I : Type} {l : Filter I} {θ : I → TorusAngles} {θ₀ : TorusAngles}
    {z : I → Configuration X} {z₀ : Configuration X}
    (hθ : Tendsto θ l (𝓝 θ₀))
    (hz : B.bundle.ConfigConvergesOn l 6 z z₀ U) :
    Tendsto (fun i => tubeSize t B (θ i) (z i)) l (𝓝 (tubeSize t B θ₀ z₀)) :=
  tendsto_size hθ (hz.cutConfig ht hB (uniqueDiffOnLeaves_of_isOpen hU) (ud_slab _) (slab_subset_domain hw)
    (fun _ hx => hcore ⟨_,hx,rfl⟩))

end Yamabe.TorusCap.Boundary.TemporalGauge

end
end OAI

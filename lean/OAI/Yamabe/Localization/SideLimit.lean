module
public import OAI.Yamabe.Localization.SmallEnergyBounds
public import OAI.Yamabe.Localization.CollarGluingDef
public import OAI.Yamabe.TorusCap.BoundaryFieldOps
public import OAI.Yamabe.TorusCap.Boundary.TemporalGaugeData
import OAI.Yamabe.Localization.FlatLimit
import OAI.Yamabe.TorusCap.Boundary.TemporalGaugeIdentities
import OAI.Yamabe.Manifolds.Bundle.TraceConvergence
import OAI.Yamabe.Manifolds.Bundle.ConfigConvergence
import OAI.Yamabe.Localization.FlatTrace
import OAI.Yamabe.Manifolds.Tube.Boundary
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity

namespace OAI

/-! # One side at the limit -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

@[expose] public noncomputable section
namespace Yamabe.Localization.Seam.Frontier
open Filter Topology Set Manifolds Monopole TorusCap TorusCap.Boundary.Collar TorusCap.Boundary.TemporalGauge
open scoped Yamabe.NormedInstances

variable {I : Type}

/-- Consequences of one-side compactness at a trace. -/
structure TraceLimitProperties (l : Filter I) (r : I → TangentialTrace) (r₀ : TangentialTrace)
    (θ : TorusAngles) (ρ : ℝ) (sizes : I → ℝ) : Prop where
  lim : Tendsto r l (𝓝 r₀)
  flat : TorusCap.Flat r₀
  small (y : Tor3) : ‖r₀ y - referenceTrace θ y‖ ≤ ρ
  clears : r₀ = referenceTrace θ → Tendsto sizes l (𝓝 0)

venues X E

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
lemma dir_mid
    {t : Tube X Tor3} (ht : t.Regular) (side : t.side ≠ .both)
    {W : Set X} (inc : t.seam ⊆ W)
    {u : X → SpinGaugeGroup} (hu : ∀ x ∈ W, ¬Inside x → u x = 1) :
    ∀ y, u (t.centralSlice y) = 1 := by
  intro y
  exact hu _ (inc (t.centralSlice_mem y)) (fun h => side (((ht.inside_centralSlice y).mp h).1))

variable {l : Filter I} [l.NeBot] {t : Tube X Tor3}
  {B : FramedBundle X Tor3 SpinGaugeGroup} {q : Equation X}
  (ready : CollarCompatible t B q) (width : 1/8 < t.width)
  (side : t.side ≠ .both)
  {L ρ : ℝ} {δ : I → ℝ} (dlim : Tendsto δ l (𝓝 0))
  {z : I → Configuration X} {θ : I → TorusAngles} {r : I → TangentialTrace}
  (smooth : ∀ᶠ i in l, B.bundle.SmoothConfig ⊤ (z i))
  (dim : ∀ᶠ i in l, SmallEnergyOn q B.bundle (z i) L (δ i) univ)
  {θ₀ : TorusAngles} (θlim : Tendsto θ l (𝓝 θ₀))
  (size : ∀ᶠ i in l, tubeSize t B (θ i) (z i) ≤ ρ)
  (htrace : ∀ᶠ i in l, ⇑(r i) = configurationPointwiseTrace t B (z i))

include ready width side dlim smooth dim θlim size htrace

lemma facts_arrive
    {W : Set X} (hw : IsOpen W) (inc : core t ⊆ W)
    {u : I → X → SpinGaugeGroup} {z₀ : Configuration X}
    (arr : Patch.SmoothGaugeLimit l q B.bundle z u z₀ W)
    (dir : ∀ᶠ i in l, ∀ x ∈ W, ¬Inside x → u i x = 1) :
    (∀ x ∈ W, z₀.v x = 0) ∧ (∀ x ∈ W, B.bundle.adjointGaugeBundle.curvature z₀.A x = 0) ∧
    ∃ r₀ : TangentialTrace, ⇑r₀ = configurationPointwiseTrace t B z₀ ∧
      TraceLimitProperties l r r₀ θ₀ ρ (fun i => tubeSize t B (θ i) (z i)) := by
  have ht := ready.tube
  have hb := ready.bundle
  have seam : t.seam ⊆ W := by
    rintro _ ⟨y, rfl⟩
    apply inc
    refine ⟨(0, y), ⟨?_, mem_univ _⟩, rfl⟩
    cases t.side <;> norm_num [times]

  have hmid := dir.mono fun _ hi => dir_mid ht side seam hi
  obtain ⟨hv,hf⟩ :=
    smallEnergy_limitFlat hb.regular_bundle ready.validEquation dlim (smooth.and dim) hw arr.gauge arr.conv
  refine ⟨hv,hf,?_⟩
  have z6 : ∀ x ∈ core t, B.bundle.SmoothConfigAt 6 z₀ x :=
    fun x hx => (arr.smooth x (inc hx)).of_le le_top

  -- Traces converge.
  obtain ⟨r',r₀,hr,hr₀,htr⟩ := arr.conv.trace ht hb hw seam
  have trace_eq : r' =ᶠ[l] r := by
    filter_upwards [htr,arr.gauge,hmid,htrace] with i h1 hg h2 h3
    apply TangentialTrace.ext
    intro y
    rw [h1, h3, seam_act_dir ht hb hw seam hg h2]

  -- Sizes converge despite gauges.
  have lim : Tendsto (fun i => tubeSize t B (θ i) (z i)) l
      (𝓝 (tubeSize t B θ₀ z₀)) := by
    refine (tendsto_tubeSize ht width hb hw inc θlim (arr.conv.of_le le_top)).congr' ?_
    filter_upwards [smooth,arr.gauge,hmid] with i hz hg hm
    exact tubeSize_dir ht width hb hw inc (fun x _ => (hz x).of_le le_top)
      (hg.of_le le_top) hm _

  refine ⟨r₀, hr₀, hr.congr' trace_eq, ?_, ?_, ?_⟩
  · rw [hr₀]
    exact seam_flat ht hb seam arr.smooth hv hf
  · intro y
    rw [hr₀, referenceTrace_apply]
    exact (trace_le ht width hb z6 θ₀ y).trans (le_of_tendsto lim size)
  · intro hr
    have e : tubeSize t B θ₀ z₀ = 0 := by
      apply tubeSize_eq_zero ht width hb z6
        (fun x hx => hv x (inc hx)) (fun x hx => hf x (inc hx))
      intro y
      rw [←hr₀, hr, referenceTrace_apply]
    rwa [e] at lim

lemma facts_side (compact : Patch.DirichletCompactOn l q B.bundle z) :
    ∃ r₀, TraceLimitProperties l r r₀ θ₀ ρ (fun i => tubeSize t B (θ i) (z i)) := by
  obtain ⟨W,hw,inc,u,z₀,arr,dir⟩ := compact _ (isCompactness_core ready.tube width)
  obtain ⟨-,-,r₀,-,h⟩ := facts_arrive ready width side dlim smooth dim θlim size htrace
    hw inc arr dir
  exact ⟨r₀,h⟩

end Yamabe.Localization.Seam.Frontier

end

end OAI

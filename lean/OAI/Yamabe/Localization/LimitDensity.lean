module
public import OAI.Yamabe.Localization.VanishingDensity
public import OAI.Yamabe.Manifolds.Bundle.SmoothConvergence
import OAI.Yamabe.Monopole.EquationRegular
import OAI.Yamabe.Monopole.Families
import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms
import OAI.Yamabe.Manifolds.Bundle.SectionNorm
import OAI.Yamabe.Manifolds.Bundle.SmoothConnections
import OAI.Yamabe.Manifolds.Bundle.ConvergentFamilies
import OAI.Yamabe.Manifolds.ChartCalculus
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity

namespace OAI

/-! # Density continuity -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public noncomputable section
namespace Yamabe.Localization.Seam.Frontier
open Filter Topology Set MeasureTheory Manifolds Monopole
open scoped Yamabe.NormedInstances

venues X E
namespace DensityComponent
variable {q : Equation X} {B : Bundle X SpinGaugeGroup} {z : Configuration X}

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
lemma continuous_den (a : DensityComponent) (bundle : B.Regular ⊤)
    (eqn : q.RegularBackground B.rotationBundle)
    (smooth : B.SmoothConfig ⊤ z) :
    Continuous (a.den q B z) := by
  unfold den
  apply Continuous.pow
  rw [continuous_iff_continuousAt]
  intro x
  rw [← continuousWithinAt_univ]
  have θ := eqn.solder x (mem_univ x)
  have A : B.adjointGaugeBundle.SmoothConnectionWithin (⊤+1) z.A univ x := (smooth.of_le le_top x).A
  cases a
  · exact Bundle.SmoothSectionWithin.continuous_norm (smooth x).v B.isometric_positiveSpinors
  · exact (Equation.vw_FplusWithin (q := q) (mem_univ x) uniqueDiffOnLeaves_univ (bundle x) θ A).continuous_norm
      B.isometric_selfDualForms
  · exact (Equation.vw_FminusWithin (q := q) (mem_univ x) uniqueDiffOnLeaves_univ (bundle x) θ A).continuous_norm
      B.isometric_antiSelfDualForms

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
/-- Joint convergence of magnitudes. -/
lemma limit_mag (a : DensityComponent) (bundle : B.Regular ⊤)
    (eqn : q.RegularBackground B.rotationBundle)
    {I : Type} {l : Filter I} {w : I → Configuration X} {W : Set X} (ho : IsOpen W)
    (hc : B.ConfigConvergesOn l ⊤ w z W) {x} (hx : x ∈ W) :
    Tendsto (fun p => a.mag q B (w p.1) p.2) (l ×ˢ 𝓝 x)
      (𝓝 (a.mag q B z x)) := by
  let g : FilterLimit l → Configuration X := FilterLimit.extend w z
  let p : FilterLimit l := .limitPoint
  have hw : B.ConfigFamilyWithin ⊤ g W p x := hc.configFamilyWithin hx
  have A : B.adjointGaugeBundle.ConnectionFamilyWithin (⊤+1) (fun t => (g t).A) univ p x :=
    (hw.A.of_le le_top).mono_of_mem_nhdsWithin (mem_univ x) uniqueDiffOnLeaves_univ (uniqueDiffOnLeaves_of_isOpen ho)
      (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx)) ((bundle.push SpinGaugeGroup.adj).of_le le_top x).regularWithin
  have θ := (eqn.regularFamily_aux (bundle.push SpinGaugeGroup.rot)).solder p x (mem_univ x)
  have hm : ContinuousAt (fun y => a.mag q B (g y.1) y.2) (p,x) := by
    cases a
    · exact (hw.v.continuous_norm (B.isometric_positiveSpinors.pull _)).continuousAt
        (continuousAt_snd (ho.mem_nhds hx))
    · exact ((Equation.vw_FplusWithin_fam (q := fun _ => q) (mem_univ x) uniqueDiffOnLeaves_univ (bundle x) θ A).continuous_norm
        (B.isometric_selfDualForms.pull _)).continuousAt univ_mem
    · exact ((Equation.vw_FminusWithin_fam (q := fun _ => q) (mem_univ x) uniqueDiffOnLeaves_univ (bundle x) θ A).continuous_norm
        (B.isometric_antiSelfDualForms.pull _)).continuousAt univ_mem
  exact hm.tendsto.comp
    ((FilterLimit.tendsto_at.comp tendsto_fst).prodMk_nhds tendsto_snd)

end DensityComponent

end Yamabe.Localization.Seam.Frontier

end

end OAI

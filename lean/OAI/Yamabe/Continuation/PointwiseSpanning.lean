module

public import OAI.Yamabe.Continuation.ProbeSource
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Sobolev.Order
public import OAI.Yamabe.Monopole.BackgroundDefs
public import OAI.Yamabe.Clutching.ChernWeil
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation
public import OAI.Yamabe.RoundSphere.Spherical
import OAI.Yamabe.Continuation.ConfigurationSources
import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms
import OAI.Yamabe.Manifolds.BumpExistence
import OAI.Yamabe.Monopole.DualityActionLaws
import OAI.Yamabe.Monopole.PointwiseStabilizers
import OAI.Yamabe.Monopole.StabilizingTuples
import OAI.Yamabe.Continuation.PrescribedValues

namespace OAI

/-!
# Hitting by probe sources
-/

namespace Yamabe.Continuation.ResolventProbe.Source
open Manifolds Sobolev Monopole Gauge RoundSphere Clutching
open scoped Yamabe.NormedInstances
set_option autoImplicit false
set_option maxSynthPendingDepth 8

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X] [ConnectedSpace X]
variable {P : Bundle X SO4} {B : Bundle X SpinGaugeGroup} {q : Equation X} {m : ℕ} [HighOrder m]

public theorem hit_aux (hs : DiffeomorphicSphere X)
    (hB : B.Regular ⊤) (hr : B.rotationBundle = P) (hq : q.RegularBackground P)
    (hn : ∀ i : Fin 3, charge q.solderForm.orient B.adjointGaugeBundle (some i) < 0)
    {x : ConfigurationSpace B (m+1)} (hx : x ∈ trilinearLocus B (m+1))
    (y : X) (w : EquationFiber)
    (hw : x ∉ freeLocus B (m+1) → Spinor.charged w.2 = 0) :
    ∃ σ : Source P, σ.configurationOperator q B m x y = w := by
  -- Choose probes exhibiting sufficient rank.
  obtain ⟨S, ⟨s₀, hs₀, hn₀⟩, hstab⟩ := exists_stab_tuple hs hB hr hq hn (sobolevConfig_config x) hx y
  let v : Spinor × ProbeTuple (↥S) :=
    ((configuration x).v y, ProbeTuple.mk fun s => s.val.eval q B (configuration x) y)
  have hv : ∃ i, AuxiliaryFiber.tri (v.2 i) ≠ 0 := by
    use ⟨s₀, hs₀⟩
    simpa only [v, ProbeTuple.mk_apply] using hn₀

  -- Orbit compatibility: the stabilizer of this input preserves the desired output.
  have he : ∀ g : GaugeGroup, finishRep _ (SpinGaugeGroup.gauge g) v = v → outRep (SpinGaugeGroup.gauge g) w = w := by
    intro g hg
    have hg' : ∀ s ∈ S,
        uRep (SpinGaugeGroup.gauge g) (s.eval q B (configuration x) y) = s.eval q B (configuration x) y := by
      intro s hs'
      simpa only [finishRep_apply, manyRep_apply, v, ProbeTuple.mk_apply] using
        congrArg (fun p : Spinor × ProbeTuple (↥S) => p.2 ⟨s, hs'⟩) hg
    by_cases hc : x ∈ freeLocus B (m+1)
    · rw [(hstab g hg').2 hc.2, map_one, map_one]
      rfl
    · obtain ⟨z, rfl⟩ := (hstab g hg').1
      rw [outRep, SpinGaugeGroup.out_apply, SpinGaugeGroup.selfDual_circle]
      exact Prod.ext rfl (SpinGaugeGroup.neg_circle_fixed _ (hw hc))

  -- Realize by prescribing on final probe values.
  have hP : P.Regular ⊤ := hr ▸ hB.rotationBundle
  obtain ⟨f, hf⟩ := exists_finish hP y hv he
  refine ⟨⟨S, f⟩, ?_⟩
  rw [configurationOperator_apply _ hB hr hq]
  exact hf

end Yamabe.Continuation.ResolventProbe.Source

end OAI

namespace OAI

public section

namespace Yamabe.Continuation.ResolventProbe.Source
open Manifolds Sobolev Monopole Gauge RoundSphere Clutching
open scoped Yamabe.NormedInstances
set_option autoImplicit false
set_option maxSynthPendingDepth 8

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X] [ConnectedSpace X]
variable {P : Bundle X SO4} {B : Bundle X SpinGaugeGroup} {q : Equation X} {m : ℕ} [HighOrder m]

/--
resolvent probe sources fill every fiber of allowed outputs.

At configurations in the free locus these are unrestricted.
At configurations outside the free locus (but still with trilinear spinor),
the charged component must vanish.
-/
theorem pointwise_span (hs : DiffeomorphicSphere X)
    (hB : B.Regular ⊤) (hr : B.rotationBundle = P) (hq : q.RegularBackground P)
    (hn : ∀ i : Fin 3, charge q.solderForm.orient B.adjointGaugeBundle (some i) < 0)
    {x : ConfigurationSpace B (m+1)} (hx : x ∈ trilinearLocus B (m+1))
    (y : X) (w : EquationFiber)
    (hw : x ∉ freeLocus B (m+1) → Spinor.charged w.2 = 0) :
    ∃ σ : Source P, σ.configurationOperator q B m x y = w :=
  hit_aux hs hB hr hq hn hx y w hw

end Yamabe.Continuation.ResolventProbe.Source

end

end OAI

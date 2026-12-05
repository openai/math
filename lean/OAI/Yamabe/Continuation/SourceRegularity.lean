module

public import OAI.Yamabe.Continuation.ProbeSource
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Monopole.FamilyDef
public import OAI.Yamabe.Gauge.ConfigurationAction
import OAI.Yamabe.Manifolds.Bundle.Projections
import OAI.Yamabe.Monopole.Families
import OAI.Yamabe.Manifolds.Bundle.SobolevConfigs
import OAI.Yamabe.Gauge.SmoothGauges
import OAI.Yamabe.Manifolds.Bundle.SobolevEmbedding
import OAI.Yamabe.Continuation.ProbeEvaluation
import OAI.Yamabe.Manifolds.Bundle.CentralGauge
import OAI.Yamabe.Manifolds.Space.Basic
import OAI.Yamabe.Manifolds.Bundle.Basic

namespace OAI

/-!
# Configuration-space properties of probe sources

Properties of the sources defined in `OAI.Yamabe.Continuation.ConfigurationSources`.
-/

namespace Yamabe.Continuation.ResolventProbe.Source
open Manifolds Sobolev Monopole Gauge
open scoped ContDiff NormedInstances

set_option maxSynthPendingDepth 8

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X]
variable {P : Bundle X SO4} {B : Bundle X SpinGaugeGroup} {m : ℕ} [HighOrder m]
variable (σ : Source P) {q : Equation X}

omit [MeasurableSpace X] [BorelSpace X] in
public theorem configurationOperator_val_aux
    (hB : B.Regular ⊤) (hr : B.rotationBundle = P) (hq : q.RegularBackground P)
    (x : ConfigurationSpace B (m+1)) :
    (σ.configurationOperator q B m x).val = σ.eval q B (configuration x) :=
  Bundle.val_toSobolev ((σ.sobolev_eval hB hr hq (sobolevConfig_config x)).lower hB.equationTarget (Nat.le_succ _))

omit [MeasurableSpace X] [BorelSpace X] in
/-- Smoothly lift the perturbation to a space of higher regularity.
This proves smoothness and compactness of the derivative. -/
private theorem exists_factor
    (hB : B.Regular ⊤) (hr : B.rotationBundle = P)
    {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {f : T → Equation X} (hf : Equation.RegularFamily P f)
    {x : T → ConfigurationSpace B (m+1)} (hx : Smooth ⊤ x) :
    ∃ u : T → OutputSpace B (m+1), ContDiff ℝ ∞ u ∧
      (fun t => σ.configurationOperator (f t) B m (x t)) = (B.equationTarget.lower (m+1) m) ∘ u := by
  have hP : P.Regular ⊤ := hr ▸ hB.rotationBundle
  have : Fact (B.Regular ⊤) := ⟨hB⟩
  let g := fun t => σ.eval (f t) B (configuration (x t))
  let u := fun t => B.equationTarget.toSobolev (m+1) (g t)
  refine ⟨u, Smooth.contDiff (n := ⊤) ?_, ?_⟩
  · intro t
    have hg : ∀ y, B.equationTarget.MixedSection ⊤ (m+1) g t y :=
      σ.mixedSection_eval hB hr hf (fun t => sa_iff_xMix.mp (hx t)) t
    exact ((Bundle.mixedSection_iff hB.equationTarget).mp hg).2
  · funext t
    have hq := hf.apply t hP
    apply HilbertSections.val_injective
    rw [Function.comp_apply, Bundle.lower_val hB.equationTarget (Nat.le_succ m), σ.configurationOperator_val_aux hB hr hq]
    exact (Bundle.val_toSobolev (σ.sobolev_eval hB hr hq (sobolevConfig_config (x t)))).symm

omit [MeasurableSpace X] [BorelSpace X] in
public theorem configurationOperator_contDiff_aux
    (hB : B.Regular ⊤) (hr : B.rotationBundle = P)
    {f : ℝ → Equation X} (hf : Equation.RegularFamily P f) :
    ContDiff ℝ ∞ (fun z : ℝ × ConfigurationSpace B (m+1) => σ.configurationOperator (f z.1) B m z.2) := by
  have hP : P.Regular ⊤ := hr ▸ hB.rotationBundle
  obtain ⟨u, hu, eq⟩ := σ.exists_factor (T := ℝ × ConfigurationSpace B (m+1))
    hB hr (hf.comp smooth_fst hP) smooth_snd
  rw [eq]
  exact (B.equationTarget.lower (m+1) m).contDiff.comp hu

omit [MeasurableSpace X] [BorelSpace X] in
public theorem configurationOperator_compact_aux
    (hB : B.Regular ⊤) (hr : B.rotationBundle = P) (hq : q.RegularBackground P)
    (x : ConfigurationSpace B (m+1)) :
    IsCompactOperator (fderiv ℝ (σ.configurationOperator q B m) x) := by
  have hP : P.Regular ⊤ := hr ▸ hB.rotationBundle
  let A := B.equationTarget.lower (m+1) m
  obtain ⟨u, hu, eq⟩ := σ.exists_factor (T := ConfigurationSpace B (m+1))
    hB hr (hq.regularFamily_aux hP) smooth_id
  have hd := (A.hasFDerivAt.comp x ((hu.differentiable (by simp) x).hasFDerivAt)).fderiv
  rw [show σ.configurationOperator q B m = A ∘ u from eq, hd]
  exact (Bundle.compact_lower hB.equationTarget (Nat.lt_succ_self m)).comp_clm (fderiv ℝ u x)

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
private theorem smoothConfig_config_one
    (hB : B.Regular ⊤) (x : ConfigurationSpace B (m+1)) :
    B.SmoothConfig 1 (configuration x) := by
  have : Fact (B.Regular ⊤) := ⟨hB⟩
  exact (sobolevConfig_config x).xSm_of_le 1 (by have := high_order m; omega)

omit [MeasurableSpace X] [BorelSpace X] in
public theorem configurationOperator_equivariant_aux
    [Fact (B.Regular ⊤)] (hr : B.rotationBundle = P) (hq : q.RegularBackground P)
    (g : SobolevGaugeGroup B (m+2)) (x : ConfigurationSpace B (m+1)) :
    σ.configurationOperator q B m ((configurationAction B (m+1)).act g x) =
      (outputRepresentation B m).lin g (σ.configurationOperator q B m x) := by
  have hB : B.Regular ⊤ := Fact.out
  have hg : B.SmoothBundleMap B 2 g.val := g.hSm (k := 2) (by have := high_order m; omega)
  apply HilbertSections.val_injective
  rw [configurationOperator_val_aux _ hB hr hq, config_configurationAction_act,
      outputRepresentation_lin, configurationOperator_val_aux _ hB hr hq]
  exact σ.eval_act hB hr hq (smoothConfig_config_one hB x) hB hr hg g.rot

omit [MeasurableSpace X] [BorelSpace X] in
private theorem tri_eval_zero
    (hB : B.Regular ⊤) (hr : B.rotationBundle = P) (hq : q.RegularBackground P)
    {x : ConfigurationSpace B (m+1)} (hx : x ∉ trilinearLocus B (m+1))
    (s : IteratedProbe P) (y : X) :
    AuxiliaryFiber.tri (s.eval q B (configuration x) y) = 0 := by
  let k := fun _ : X => SpinGaugeGroup.gauge GaugeGroup.triFlip
  have hk : B.SmoothBundleMap B 2 k := B.smoothBundleMap_triFlip.of_le le_top
  have hak : B.act B k (configuration x) = configuration x :=
    (B.act_triFlip_fixed_iff _).mpr (fun z => of_not_not fun hn => hx ⟨z, hn⟩)
  have he := s.eval_act hB hr hq (smoothConfig_config_one hB x) hB hr hk
    (fun _ => SpinGaugeGroup.rot_gauge _)
  rw [hak] at he
  rw [AuxiliaryFiber.tri_apply, ← SpinGaugeGroup.pos_triFlip_fixed_iff, ← pos_uRep]
  exact congrArg AuxiliaryFiber.pos (congrFun he.symm y)

omit [MeasurableSpace X] [BorelSpace X] in
public theorem configurationOperator_zero_aux
    (hB : B.Regular ⊤) (hr : B.rotationBundle = P) (hq : q.RegularBackground P)
    {x : ConfigurationSpace B (m+1)} (hx : x ∉ trilinearLocus B (m+1)) :
    σ.configurationOperator q B m x = 0 := by
  apply HilbertSections.val_injective
  rw [configurationOperator_val_aux _ hB hr hq]
  funext y
  apply σ.finish.vanish
  intro i
  rw [ProbeTuple.mk_apply]
  exact tri_eval_zero hB hr hq hx i.val y

end Yamabe.Continuation.ResolventProbe.Source

end OAI

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.ChordRegularity
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SymmetricFields

/-!
# Lipschitz operations on fields
For *Arithmetic estimates* §C.9.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S : Type} {X : Type*} [MetricSpace X] {f g : S → X} {t : S → I} {θ : S → ℝ}

section
variable [PseudoMetricSpace S] {U : Set S}

theorem gap_local (hf : LocallyLipschitzOn U f) (hg : LocallyLipschitzOn U g) :
    LocallyLipschitzOn U (gap f g) := by
  exact locallyLipschitzOn_iff_restrict.mpr
    (LipschitzWith.dist.locallyLipschitz.comp (hf.restrict.prodMk hg.restrict))

theorem signed_local (hf : LocallyLipschitzOn U f) (hg : LocallyLipschitzOn U g)
    (ht : LocallyLipschitzOn U t) : LocallyLipschitzOn U (signed f g t) := by
  have t' : LocallyLipschitz (fun x : U => (t x : ℝ)) := ht.restrict
  have h : ContDiff ℝ 1 (fun p : ℝ × ℝ => (1 - 2 * p.1) * p.2) := by fun_prop
  exact locallyLipschitzOn_iff_restrict.mpr
    (h.locallyLipschitz.comp (t'.prodMk (gap_local hf hg).restrict))

theorem meet_local [Space X] (hf : LocallyLipschitzOn U f) (hg : LocallyLipschitzOn U g)
    (ht : LocallyLipschitzOn U t) : LocallyLipschitzOn U (meet f g t) :=
  chord_local hf hg ht

theorem tilt_local (hl : LocallyLipschitzOn U θ)
    (ht : ∀ x ∈ U, (t x : ℝ) = Real.sin (θ x) ^ 2) :
    LocallyLipschitzOn U t := by
  refine locallyLipschitzOn_iff_restrict.mpr ?_
  change LocallyLipschitz (fun x : U => (t x : ℝ))
  rw [show (fun x : U => (t x : ℝ)) = fun x : U => Real.sin (θ x) ^ 2 by
    exact funext fun x => ht x x.property]
  have h : ContDiff ℝ 1 (fun a => Real.sin a ^ 2) := Real.contDiff_sin.pow _
  exact h.locallyLipschitz.comp hl.restrict

end

variable [TopologicalSpace S] [ChartedSpace ℂ S]

theorem gap_lip (hf : Lip f) (hg : Lip g) : Lip (gap f g) :=
  fun c => gap_local (hf c) (hg c)

theorem signed_lip (hf : Lip f) (hg : Lip g) (ht : Lip t) : Lip (signed f g t) :=
  fun c => signed_local (hf c) (hg c) (ht c)

theorem meet_lip [Space X] (hf : Lip f) (hg : Lip g) (ht : Lip t) : Lip (meet f g t) :=
  hf.chord hg ht

theorem tilt_lip (hl : Lip θ)
    (ht : ∀ x, (t x : ℝ) = Real.sin (θ x) ^ 2) :
    Lip t :=
  fun c => tilt_local (hl c) fun _ _ => ht _

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery

module

public import OAI.Yamabe.Polarization.Basic
public import OAI.Yamabe.ComplexStructures
public import OAI.Yamabe.Index.SymmetryOperators
public import OAI.Yamabe.Gauge.Configuration
public import OAI.Yamabe.Sobolev.Domain
import OAI.Yamabe.Manifolds.Bundle.SobolevEmbedding
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity

/-!
A bundle polarization acts by bounded complex structures on all three Sobolev spaces of the
gauge problem.
-/

namespace OAI

public section
noncomputable section

set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances

namespace Yamabe.Polarization
open Manifolds Sobolev Monopole Gauge Index.GaugeSign

/-! ## Intertwining when two patterns are related by `turn` -/

section

variable {q p : SymbolAction} {k : SpinGaugeGroup}

theorem glyph_of_changeFrame (h : q = changeFrame k p) : fiberAction k * p = q * fiberAction k := by
  rw [h, changeFrame_def, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

theorem adGauge_of_changeFrame (h : q = changeFrame k p) (v : GaugeAlgebra) :
    SpinGaugeGroup.adGauge k (p.1 v) = q.1 (SpinGaugeGroup.adGauge k v) :=
  congrArg (fun z : SymbolAction => z.1 v) (glyph_of_changeFrame h)

theorem pos_of_changeFrame (h : q = changeFrame k p) (v : Spinor) :
    SpinGaugeGroup.pos k (p.2 v) = q.2 (SpinGaugeGroup.pos k v) :=
  congrArg (fun z : SymbolAction => z.2 v) (glyph_of_changeFrame h)

theorem neg_of_changeFrame (h : q = changeFrame k p) (hq : IsFiberPolarization q) (v : Spinor) :
    SpinGaugeGroup.neg k (p.2 v) = q.2 (SpinGaugeGroup.neg k v) := by
  -- The two chiral actions differ by a quaternion.
  obtain ⟨x, rfl⟩ := SpinGaugeGroup.proj_surjective k
  have step (w : Spinor) :
      SpinGaugeGroup.neg (SpinGaugeGroup.proj x) w =
        Spinor.spin (x.1.2 * x.1.1⁻¹) (SpinGaugeGroup.pos (SpinGaugeGroup.proj x) w) := by
    change _ = (Spinor.spin _ * SpinGaugeGroup.pos (SpinGaugeGroup.proj x)) w
    rw [SpinGaugeGroup.neg_proj, SpinGaugeGroup.pos_proj, ← mul_assoc, ← map_mul, inv_mul_cancel_right]
  rw [step, step, Spinor.spin_def, Spinor.spin_def, pos_of_changeFrame h]
  exact DFunLike.congr_fun (hq.commutes_with_scalar _).symm.eq _

theorem sd_of_changeFrame (h : q = changeFrame k p) (v : DualityComponents GaugeAlgebra) :
    SpinGaugeGroup.selfDual k (DualityComponents.mapL p.1 v) = DualityComponents.mapL q.1 (SpinGaugeGroup.selfDual k v) := by
  rw [SpinGaugeGroup.selfDual_apply, DualityComponents.rotMap_apply, DualityComponents.rotMap_apply, ← DualityComponents.mapL_rot]
  exact DualityComponents.ext fun i => adGauge_of_changeFrame h _

end

/-! ## Complex structures -/

namespace IsPolarization
section
variable {X : Type} [TopologicalSpace X] [Space X]
variable {B : Bundle X SpinGaugeGroup} {p : X → SymbolAction} (hp : IsPolarization B p)
include hp

theorem ga_sq (x : X) (v : GaugeAlgebra) : (p x).1 ((p x).1 v) = -v := by
  change (p x ^ 2).1 v = -v
  rw [hp.square]
  rfl

theorem matter_sq (x : X) (v : Spinor) : (p x).2 ((p x).2 v) = -v := by
  change (p x ^ 2).2 v = -v
  rw [hp.square]
  rfl

end

sobModels X E
variable [CompactSpace X]

include E

section Lift

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {P : VectorBundle X V} (hP : P.Regular ⊤) {f : X → V →L[ℝ] V} (hf : (P.hom P).SmoothSection ⊤ f)
include hP hf

private theorem eval (m : ℕ) [HighOrder m] (z : P.SobolevSections m) (x : X) :
    P.mapSobolev P m f z x = f x (z x) :=
  Bundle.mapSobolev_apply hP hP (hf.sob (hP.hom hP)) z x

private def lift (hs : ∀ x v, f x (f x v) = -v) (m : ℕ) [HighOrder m] :
    ComplexStructure (P.SobolevSections m) where
  toCLM := P.mapSobolev P m f
  sq z := HilbertSections.ext fun x => by rw [eval hP hf, eval hP hf, hs]; rfl

end Lift

variable {B : Bundle X SpinGaugeGroup} [hB : Fact (B.Regular ⊤)] {p : X → SymbolAction} (hp : IsPolarization B p)
variable (m : ℕ) [HighOrder m]

/-- The pattern's complex structure on infinitesimal gauges. -/
def gaugeStructure : ComplexStructure (B.gaugeAlgebraBundle.SobolevSections m) :=
  lift hB.out.gaugeAlgebraBundle hp.ga hp.ga_sq m

/-- The pattern's complex structure on configuration variations. -/
def fieldStructure : ComplexStructure (ConfigurationSpace B m) :=
  lift hB.out.configDifferences hp.toIsSymbolSymmetry.config_smooth (fun x _ => Prod.ext
    (ContinuousLinearMap.ext fun _ => hp.ga_sq x _) (hp.matter_sq x _)) m

/-- The pattern's complex structure on equation-output space. -/
def equationStructure : ComplexStructure (OutputSpace B m) :=
  lift hB.out.equationTarget hp.toIsSymbolSymmetry.out_smooth (fun x _ => Prod.ext
    (DualityComponents.ext fun _ => hp.ga_sq x _) (hp.matter_sq x _)) m

theorem gaugeStructure_toL : (hp.gaugeStructure m).toCLM = B.gaugeAlgebraBundle.mapSobolev _ m
    (fun x => (p x).1) := by rfl

theorem fieldStructure_toL : (hp.fieldStructure m).toCLM = B.configDifferences.mapSobolev _ m
    (configurationAction p) := by rfl

theorem equationStructure_toL : (hp.equationStructure m).toCLM = B.equationTarget.mapSobolev _ m
    (outputAction p) := by rfl

variable {m}

theorem gaugeStructure_apply (z : B.gaugeAlgebraBundle.SobolevSections m) (x : X) :
    hp.gaugeStructure m z x = (p x).1 (z x) :=
  eval hB.out.gaugeAlgebraBundle hp.ga m z x

theorem fieldStructure_apply (z : ConfigurationSpace B m) (x : X) :
    hp.fieldStructure m z x = configurationAction p x (z x) :=
  eval hB.out.configDifferences hp.toIsSymbolSymmetry.config_smooth m z x

theorem equationStructure_apply (z : OutputSpace B m) (x : X) :
    hp.equationStructure m z x = outputAction p x (z x) :=
  eval hB.out.equationTarget hp.toIsSymbolSymmetry.out_smooth m z x

end IsPolarization
end Yamabe.Polarization

end

end

end OAI

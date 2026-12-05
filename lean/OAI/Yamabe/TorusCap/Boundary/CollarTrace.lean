module

public import OAI.Yamabe.TorusCap.Boundary.CollarTraceDefinitions
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Sobolev.Domain
import OAI.Yamabe.TorusCap.Boundary.CollarPacked

namespace OAI

set_option autoImplicit false
public section

noncomputable section
namespace Yamabe.TorusCap.Boundary.Collar
open RestrictionCalculus
open Yamabe.Manifolds Yamabe.Monopole

open Gauge Sobolev OAI.Yamabe.Boundary

venues X EX
include EX
variable [CompactSpace X] [DimensionLEFour EX]

variable {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup} {q : Equation X}
variable {m : ℕ} [HighOrder m] {i : ℕ}

omit [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [DimensionLEFour EX] in
theorem configurationTrace_apply (t : Tube X Tor3) (B : FramedBundle X Tor3 SpinGaugeGroup)
    (m : ℕ) (x : ConfigurationSpace B.bundle m) :
    configurationTrace t B m x = Modes.map BoundaryFiber.tanL (configurationJets t B m 0 x) := by
  rfl

omit [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [DimensionLEFour EX] in
theorem variationTrace_apply (t : Tube X Tor3) (B : FramedBundle X Tor3 SpinGaugeGroup) (m : ℕ)
    (x : ConfigurationSpace B.bundle m) :
    variationTrace t B m x = Modes.map BoundaryFiber.tanL (variationJets t B m 0 x) := by
  rfl

namespace CollarCompatible

variable (h : CollarCompatible t B q)
include h

omit EX h in
private theorem surjective_tan {Z : Type} {m : ℕ} [HighOrder m]
    (j : Z → (i : Fin m) → Trace (m-i) BoundaryFiber)
    (hj : Function.Surjective j) :
    Function.Surjective (fun x => Modes.map BoundaryFiber.tanL (j x ⟨0,level_pos⟩)) := by
  rintro y
  let a : Fin m := ⟨0,level_pos⟩
  let w : (i : Fin m) → Trace (m-i) BoundaryFiber := Function.update 0 a (Modes.map BoundaryFiber.ofTan y)
  obtain ⟨x, hx⟩ := hj w
  refine ⟨x, ?_⟩
  change Modes.map BoundaryFiber.tanL (j x a) = y
  rw [hx, show w a = Modes.map BoundaryFiber.ofTan y from Function.update_self ..]
  apply Modes.coef_injective
  simp

section

omit [MeasurableSpace X] [BorelSpace X]

theorem regGerm_variationLocal (x : ConfigurationSpace B.bundle m) : Jet.SobolevGerm m t.side
    (variationLocal t B x) :=
  regGerm_of_rep h.tube (h.bundle.push fullSymbol.ρ) _ Bochner.packConfiguration (variationLocal_rep h x)

theorem variationJets_coef (hi : i < m) (x : ConfigurationSpace B.bundle m) :
    (variationJets t B m i x).coef = Jet.coeff t.side (variationLocal t B x) i := by
  rw [variationJets_eq h hi]; exact coefV h hi x

theorem variationJets_eval_zero (x : ConfigurationSpace B.bundle m) :
    (variationJets t B m 0 x).eval = (fun y => variationLocal t B x (0,y)) :=
  eval_of_coef (regGerm_variationLocal h x) (variationJets_coef h level_pos x)

theorem variationJets_surjective :
    Function.Surjective
      (fun x => fun i : Fin m => variationJets t B m i x) :=
  surjective_mapped_jets h.tube (h.bundle.push fullSymbol.ρ)
    (bijective_sobolevDomainIdentification h.bundle.regular_bundle (solder_ready h)).surjective Bochner.packConfiguration
    (fun x i => variationJets_eq h i.isLt x)

theorem variationTrace_eval (x : ConfigurationSpace B.bundle m) :
    (variationTrace t B m x).eval = variationPointwiseTrace t B x := by
  rw [variationTrace_apply]
  simpa only [BoundaryFiber.tanL_apply] using!
    eval_map_of_coef (regGerm_variationLocal h x) (variationJets_coef h level_pos x) BoundaryFiber.tanL

theorem variationTrace_surjective : Function.Surjective (variationTrace t B m) :=
  surjective_tan (fun x i => variationJets t B m i x) (variationJets_surjective h)

theorem regGerm_configurationLocal (x : ConfigurationSpace B.bundle m) :
    Jet.SobolevGerm m t.side (configurationLocal t B (configuration x)) := by
  obtain ⟨a, ha⟩ := exists_basepoint h.tube h.bundle m
  exact (regGerm_variationLocal h (x - a)).congr (configurationLocal_base ha x)

theorem configurationJets_coef (hi : i < m) (x : ConfigurationSpace B.bundle m) :
    (configurationJets t B m i x).coef = Jet.coeff t.side (configurationLocal t B (configuration x)) i :=
  (jets_packed h hi).1 x

theorem configurationJets_eval_zero (x : ConfigurationSpace B.bundle m) :
    (configurationJets t B m 0 x).eval = (fun y => configurationLocal t B (configuration x) (0,y)) :=
  eval_of_coef (regGerm_configurationLocal h x) (configurationJets_coef h level_pos x)

theorem configurationJets_surjective :
    Function.Surjective
      (fun x => fun i : Fin m => configurationJets t B m i x) := by
  intro w
  obtain ⟨x, hx⟩ := variationJets_surjective (m := m) h (fun i => w i - configurationJets t B m i 0)
  refine ⟨x +ᵥ (0 : ConfigurationSpace B.bundle m), funext fun i => ?_⟩
  change configurationJets t B m i (x +ᵥ (0 : ConfigurationSpace B.bundle m)) = w i
  rw [ContinuousAffineMap.map_vadd]
  exact (eq_sub_iff_add_eq.mp (congrFun hx i))

theorem configurationTrace_eval (x : ConfigurationSpace B.bundle m) :
    (configurationTrace t B m x).eval = configurationPointwiseTrace t B (configuration x) := by
  rw [configurationTrace_apply]
  simpa only [BoundaryFiber.tanL_apply] using!
    eval_map_of_coef (regGerm_configurationLocal h x) (configurationJets_coef h level_pos x) BoundaryFiber.tanL

theorem configurationTrace_surjective : Function.Surjective (configurationTrace t B m) :=
  surjective_tan (fun x i => configurationJets t B m i x) (configurationJets_surjective h)

end

end CollarCompatible

end Yamabe.TorusCap.Boundary.Collar

end
end
end OAI

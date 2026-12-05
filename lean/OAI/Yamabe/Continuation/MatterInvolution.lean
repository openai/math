module

public import OAI.Yamabe.Continuation.MatterSign
import OAI.Yamabe.Manifolds.Bundle.CentralGauge
import OAI.Yamabe.Gauge.SmoothGauges
import OAI.Yamabe.Monopole.DualityActionLaws
import OAI.Yamabe.Manifolds.Bundle.Tensors

namespace OAI

namespace Yamabe.Continuation.PerturbedEquations.CircleFixed

open Yamabe Manifolds Gauge Sobolev Monopole
open scoped Yamabe.NormedInstances

set_option maxSynthPendingDepth 8

/-! ## The involution on matter -/

private theorem sign_inv (v : Spinor) :
    Spinor.tri (Spinor.tri v - Spinor.charged v) -
      Spinor.charged (Spinor.tri v - Spinor.charged v) = v := by
  simp [Spinor.tri_add_charged]

private theorem sign_eq (v : Spinor) :
    Spinor.tri v - Spinor.charged v = v ↔ Spinor.charged v = 0 := by
  constructor
  · intro h
    apply (smul_eq_zero.mp ?_).resolve_left (show (2:ℝ) ≠ 0 from by norm_num)
    rw [two_smul ℝ]
    have ha := congrArg Spinor.charged h
    rw [map_sub, Spinor.charged_tri, Spinor.charged_charged, zero_sub] at ha
    exact (congrArg (· + Spinor.charged v) ha.symm).trans (neg_add_cancel _)
  · intro h
    simpa only [h, sub_zero, add_zero] using Spinor.tri_add_charged v

local notation "κ" => SpinGaugeGroup.gauge.comp GaugeGroup.circle

private theorem k_central (z : Circle) (g : SpinGaugeGroup) : κ z * g = g * κ z :=
  (SpinGaugeGroup.commute_circle g z).eq.symm

private theorem circle_sign (v : Spinor) :
    Spinor.gauge (GaugeGroup.circle (-1)) v = Spinor.tri v - Spinor.charged v := by
  rw [Spinor.gauge_circle, ← Spinor.plus_add_minus]
  simp only [Circle.coe_neg, Circle.coe_one, map_neg, map_one, neg_smul, one_smul]
  abel

public theorem outSign_involutive : Function.Involutive outSign :=
  fun w => Prod.ext rfl (sign_inv w.2)

public theorem outSign_fixed_iff (w : EquationFiber) : outSign w = w ↔ Spinor.charged w.2 = 0 :=
  (Iff.trans
    ⟨fun h => congrArg Prod.snd h, fun h => Prod.ext rfl h⟩
    (sign_eq w.2))

private theorem out_action (z : Circle) (w : EquationFiber) :
    SpinGaugeGroup.out (κ z) w = (w.1, Spinor.gauge (GaugeGroup.circle z) w.2) := by
  change SpinGaugeGroup.out (SpinGaugeGroup.gauge (GaugeGroup.circle z)) w = _
  rw [SpinGaugeGroup.out_apply, SpinGaugeGroup.selfDual_circle, SpinGaugeGroup.neg_gauge]
  rfl

sobModels X E

variable [CompactSpace X] (B : Bundle X SpinGaugeGroup) [Fact (B.Regular ⊤)]
    (m : ℕ) [HighOrder m]
include E

omit E [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DimensionLEFour E]
    [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤]
    [CompactSpace X] [Fact (B.Regular ⊤)] in
public theorem outSign_smooth : (B.equationTarget.hom B.equationTarget).SmoothSection ⊤
    (fun _ => outSign) := by
  rw [B.equationTarget_eq_push]
  apply Bundle.smoothSection_intertwiner_push
  intro g w
  refine Prod.ext rfl ?_
  change Spinor.tri (SpinGaugeGroup.neg g w.2) - Spinor.charged (SpinGaugeGroup.neg g w.2) =
    SpinGaugeGroup.neg g (Spinor.tri w.2 - Spinor.charged w.2)
  rw [SpinGaugeGroup.tri_neg, SpinGaugeGroup.charged_neg, map_sub]

/-! ## Circle of constant gauges -/

omit E [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DimensionLEFour E]
    [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤]
    [CompactSpace X] [Fact (B.Regular ⊤)] in
private theorem fam :
    (B.pull Prod.snd).SmoothBundleMap (B.pull Prod.snd) ⊤ (fun p : Circle × X => κ p.1) := by
  apply (Bundle.smoothBundleMap_iff_of_commute _ (fun p g => SpinGaugeGroup.commute_circle g p.1)).mpr
  exact (κ).smooth.comp smooth_fst

private theorem gaugeCircle_exists : ∃ c : Circle →G SobolevGaugeGroup B m, ∀ z x, c z x = κ z := by
  obtain ⟨f, hf, sm⟩ := SobolevGaugeGroup.exists_smooth_family B m
    (u := fun z _ => κ z) (fun z _ => SpinGaugeGroup.rot_gauge _) (fam B)
  refine ⟨{ toFun := f, smooth' := sm, map_one' := ?_, map_mul' := ?_ }, hf⟩
  · apply SobolevGaugeGroup.ext; intro x
    rw [hf, map_one]; rfl
  · intro z w; apply SobolevGaugeGroup.ext; intro x
    rw [hf, map_mul]
    exact congrArg₂ (· * ·) (hf z x).symm (hf w x).symm

public theorem gaugeCircle_apply (z : Circle) (x : X) :
    gaugeCircle B m z x = SpinGaugeGroup.gauge (GaugeGroup.circle z) :=
  Classical.epsilon_spec (gaugeCircle_exists B m) z x

public theorem gaugeCircle_injective [Nonempty X] : Function.Injective (gaugeCircle B m) := by
  intro z w h
  apply GaugeGroup.circle_injective
  apply SpinGaugeGroup.gauge_injective
  obtain ⟨x⟩ := ‹Nonempty X›
  rw [← gaugeCircle_apply B m z x, ← gaugeCircle_apply B m w x, h]

public theorem gaugeCircle_central (z : Circle) (g : SobolevGaugeGroup B m) :
    gaugeCircle B m z * g = g * gaugeCircle B m z := by
  apply SobolevGaugeGroup.ext
  intro x
  change gaugeCircle B m z x * g x = g x * gaugeCircle B m z x
  rw [gaugeCircle_apply]
  exact k_central z _

/-! ## Action on configurations -/

private theorem config_action (z : Circle) (v : ConfigurationSpace B m) (x : X) :
    (configurationAction B m).act (gaugeCircle B (m+1) z) v x =
      ((v x).1, Spinor.gauge (GaugeGroup.circle z) (v x).2) := by
  have h := config_configurationAction_act (gaugeCircle B (m+1) z) v
  rw [show (gaugeCircle B (m+1) z).val = _ from funext (gaugeCircle_apply B (m+1) z)] at h
  apply Prod.ext
  · have hA := congrArg Configuration.A h
    rw [Bundle.act_A_circle] at hA
    exact add_left_cancel (congrFun hA x)
  · rw [← SpinGaugeGroup.pos_gauge]
    exact congrFun (congrArg Configuration.v h) x

public theorem gaugeCircle_noshift (z : Circle) :
    (configurationAction B m).shift (gaugeCircle B (m+1) z) = 0 := by
  suffices (configurationAction B m).act (gaugeCircle B (m+1) z) 0 = 0 by
    simpa [AffineAction.act] using this
  apply HilbertSections.ext; intro x
  rw [config_action]
  exact Prod.ext rfl (map_zero _)

private theorem config_lin (z : Circle) (v : ConfigurationSpace B m) (x : X) :
    (configurationAction B m).lin (gaugeCircle B (m+1) z) v x =
      ((v x).1, Spinor.gauge (GaugeGroup.circle z) (v x).2) := by
  simpa only [AffineAction.act, gaugeCircle_noshift, add_zero] using config_action B m z v x

public theorem cfgSign_apply (v : ConfigurationSpace B m) (x : X) :
    cfgSign B m v x = ((v x).1, Spinor.tri (v x).2 - Spinor.charged (v x).2) := by
  rw [← circle_sign]
  exact config_lin B m _ v x

public theorem cfgSign_involutive : Function.Involutive (cfgSign B m) := by
  intro v; apply HilbertSections.ext; intro x
  rw [cfgSign_apply, cfgSign_apply]
  exact Prod.ext rfl (sign_inv _)

public theorem cfgSign_fixed_iff (v : ConfigurationSpace B m) :
    cfgSign B m v = v ↔ ∀ x, Spinor.charged (v x).2 = 0 := by
  constructor
  · intro h x
    apply (sign_eq _).mp
    have hx := congrArg (fun w : ConfigurationSpace B m => w x) h
    rw [cfgSign_apply] at hx
    exact congrArg Prod.snd hx
  · intro h
    apply HilbertSections.ext; intro x; rw [cfgSign_apply]
    exact Prod.ext rfl ((sign_eq _).mpr (h x))

public theorem cfgSign_fixed_circle (v : Fixed (cfgSign B m)) (z : Circle) :
    (configurationAction B m).lin (gaugeCircle B (m+1) z) v = v := by
  apply HilbertSections.ext; intro x
  rw [config_lin]
  exact Prod.ext rfl (Spinor.fixed_circle z ((cfgSign_fixed_iff B m v.val).mp v.2 x))

public theorem freeLocus_split :
    freeLocus B m = trilinearLocus B m \ (Fixed (cfgSign B m) : Set (ConfigurationSpace B m)) := by
  ext v
  change (_ ∧ ∃ x, Spinor.charged (v x).2 ≠ 0) ↔ (_ ∧ ¬ cfgSign B m v = v)
  rw [cfgSign_fixed_iff, not_forall]

/-! ## Action on equations -/

private theorem eq_lin (z : Circle) (v : OutputSpace B m) (x : X) :
    (outputRepresentation B m).lin (gaugeCircle B (m+2) z) v x =
      ((v x).1, Spinor.gauge (GaugeGroup.circle z) (v x).2) := by
  rw [outputRepresentation_lin, Output.act, gaugeCircle_apply]
  exact out_action z _

public theorem eqSign_apply (v : OutputSpace B m) (x : X) : eqSign B m v x = outSign (v x) :=
  (eq_lin B m _ v x).trans (Prod.ext rfl (circle_sign _))

public theorem eqSign_involutive : Function.Involutive (eqSign B m) := by
  intro v; apply HilbertSections.ext; intro x
  rw [eqSign_apply, eqSign_apply, outSign_involutive]

public theorem eqSign_fixed_iff (v : OutputSpace B m) :
    eqSign B m v = v ↔ ∀ x, Spinor.charged (v x).2 = 0 := by
  simp only [HilbertSections.ext_iff, eqSign_apply, outSign_fixed_iff]

public theorem eqSign_fixed_circle (v : Fixed (eqSign B m)) (z : Circle) :
    (outputRepresentation B m).lin (gaugeCircle B (m+2) z) v = v := by
  apply HilbertSections.ext; intro x
  rw [eq_lin]
  exact Prod.ext rfl (Spinor.fixed_circle z ((eqSign_fixed_iff B m v.val).mp v.2 x))

end Yamabe.Continuation.PerturbedEquations.CircleFixed

end OAI

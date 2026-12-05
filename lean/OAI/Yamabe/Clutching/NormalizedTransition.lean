module

public import OAI.Yamabe.Clutching.EquatorialRetraction
public import OAI.Yamabe.Clutching.QuaternionPowers
public import OAI.Yamabe.Monopole.ConfigurationSpin
public import OAI.Yamabe.Clutching.ChernWeil
public import OAI.Yamabe.Clutching.ChargeLattice
public import OAI.Yamabe.Manifolds.Orientation.Standard
public import OAI.Yamabe.Manifolds.MeasuredManifold
import OAI.Yamabe.Clutching.Trivialization
import OAI.Yamabe.Clutching.SmoothHopf
import OAI.Yamabe.Clutching.ChargeNormalization

namespace OAI

/-! Tags by normalized transitions. Working over a fixed wheel and spin bundle.
* Hopf gives existence.
* Equal tags give isomorphism.
* Tags compute charges.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Yamabe.Clutching.Classification

open Manifolds RoundSphere
open Set Filter Topology

open Monopole

venue X E4
variable {w : RadialChart X} {S : Bundle X Spin4} {B B' : Bundle X SpinGaugeGroup} {n : Fin 3 → ℤ}

/-- Canonical transition projected to the effective gauge group. -/
def transition (n : Fin 3 → ℤ) : Sp1 → GaugeGroup :=
  GaugeGroup.proj ∘ clutchLift n

def HasClutchDegrees (w : RadialChart X) (S : Bundle X Spin4) (B : Bundle X SpinGaugeGroup)
    (n : Fin 3 → ℤ) : Prop :=
  ∃ P : Bundle X GaugeGroup, B = S.spinCombine P ∧ w.Presents P (transition n)

omit [MeasurableSpace X] [BorelSpace X] in
/-- Gauge classification. -/
theorem present (w : RadialChart X) {P : Bundle X GaugeGroup} (hP : P.Regular ⊤) :
    ∃ n, w.Presents P (transition n) := by
  obtain ⟨u, hu⟩ := start (w.inside.frame hP.regularOn) (w.outside.frame hP.regularOn)
  have hf := w.presents_of_hasTransition hu
  obtain ⟨n, H, hH, h₀, h₁⟩ := hopf_smooth_gau _ (w.presents_smooth hf)
  exact ⟨n, w.presents_homotopic hf hH (h₀ 0 le_rfl) (h₁ 1 le_rfl)⟩

omit [MeasurableSpace X] [BorelSpace X] in
/-- Extract effective gauge bundle and classify it. -/
theorem tagged (w : RadialChart X) (hS : S.Regular ⊤) (hB : B.Regular ⊤)
    (hr : B.rotationBundle = S.spinRot) :
    ∃ n, HasClutchDegrees w S B n := by
  obtain ⟨n, h⟩ := present w (hS.spinExtract hB hr)
  exact ⟨n, _, (Bundle.spinCombine_spinExtract hr).symm, h⟩

omit [Model X E4] [MeasurableSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem HasClutchDegrees.iso (h : HasClutchDegrees w S B n) (h' : HasClutchDegrees w S B' n) :
    ∃ g, B.Gauge B' ⊤ g := by
  obtain ⟨P, rfl, h⟩ := h
  obtain ⟨P', rfl, h'⟩ := h'
  obtain ⟨f, hf⟩ := HasTransition.iso h h' w.isOpen w.outOpen w.cover
  exact ⟨_, (Bundle.spinGauge_iff S).mpr hf⟩

omit [Model X E4] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace
    X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem HasClutchDegrees.adj (h : HasClutchDegrees w S B n) :
    w.Presents B.adjointGaugeBundle (AdjointGaugeGroup.proj ∘ transition n) := by
  obtain ⟨P, rfl, h⟩ := h
  rw [Bundle.adjointGaugeBundle_spinCombine]
  exact HasTransition.push h AdjointGaugeGroup.proj

def RadialChart.Positive (w : RadialChart X) (o : Orientation X) : Prop :=
  o.Regular ∧ (Orientation.rn 4).PreservesOrientation o w.e

variable [Boundaryless X] [CompactSpace X] {o : Orientation X}

theorem HasClutchDegrees.charge_eq (h : HasClutchDegrees w S B n) (hp : w.Positive o)
    (hB : B.Regular ⊤) :
    charge o B.adjointGaugeBundle = ofTriple n := by
  obtain ⟨a, b, ha, hb, hab⟩ := h.adj
  refine charge_of_clutch _ _ hp.1 (hB.push SpinGaugeGroup.adj) w.e w.inv w.left w.sm w.inv_smoothOn
    w.isOpen hp.2 b a hb ha n ?_
  intro x hx
  rw [hab _ (w.maps hx), Function.comp_apply, w.direction_e]
  rfl

theorem classify (hp : w.Positive o) (hS : S.Regular ⊤)
    (hB : B.Regular ⊤) (hr : B.rotationBundle = S.spinRot) :
    chargeLattice (charge o B.adjointGaugeBundle) ∧
      ∀ B' : Bundle X SpinGaugeGroup, B'.Regular ⊤ → B'.rotationBundle = S.spinRot →
        charge o B.adjointGaugeBundle = charge o B'.adjointGaugeBundle → ∃ g, B.Gauge B' ⊤ g := by
  obtain ⟨n, h⟩ := tagged w hS hB hr
  rw [h.charge_eq hp hB]
  refine ⟨chargeLattice_ofTriple n, ?_⟩
  intro B' hB' hr' hk
  obtain ⟨m, h'⟩ := tagged w hS hB' hr'
  obtain rfl : n = m := ofTriple_injective (hk.trans (h'.charge_eq hp hB'))
  exact h.iso h'

end Yamabe.Clutching.Classification

end

end

end OAI

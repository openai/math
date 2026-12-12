module

public import OAI.Yamabe.RoundObstruction.CountedEndpoint
public import OAI.Yamabe.Monopole.EquationPullbackDef
import OAI.Yamabe.RoundObstruction.SobolevEndpoint
import OAI.Yamabe.Fredholm.GaugeIsomorphism
import OAI.Yamabe.Manifolds.Bundle.CombinedLift
import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms
import OAI.Yamabe.Monopole.EquationPullback
import OAI.Yamabe.Clutching.Charge
import OAI.Yamabe.Fredholm.LinearSign

/-!
# Pullback of the monopole degree

For an oriented diffeomorphism, transport the degree at the target charge and the exclusion of
solutions at lower charges. The two steps can use different lifts to combined bundles.
-/

namespace OAI

namespace Yamabe.RoundObstruction

open Yamabe.Manifolds Yamabe.Monopole Yamabe.Clutching
open scoped Yamabe.NormedInstances

venue X (Rn 4)
venue Y (Rn 4)
variable {P : Bundle X SO4} {S : Bundle Y SO4} {B : Bundle X SpinGaugeGroup} {C : Bundle Y SpinGaugeGroup}

variable {e : X ≃ₜ Y} {u : X → SpinGaugeGroup}

omit [Model X (Rn 4)] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [Model Y (Rn 4)] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] [RegularModel Y ⊤] in
/-- Given a combined bundle on `Y`, we can refit its pullback to have prescribed
rotation bundle `P`, lifting the given rotation-bundle isomorphism. -/
private theorem exists_pullbackBundle (he : Smooth ⊤ e) (hP : P.Regular ⊤) (hC : C.Regular ⊤)
    (hu : (C.pull e).rotationBundle.SmoothBundleMap P ⊤ (SpinGaugeGroup.rot ∘ u)) :
    ∃ B : Bundle X SpinGaugeGroup, B.Regular ⊤ ∧ B.rotationBundle = P ∧ (C.pull e).SmoothBundleMap B ⊤ u :=
  ⟨(C.pull e).fit P u, (hC.pull he).fit hP hu, Bundle.rotationBundle_fit .., hu.fit (hC.pull he) hP⟩

omit [Model X (Rn 4)] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [Model Y (Rn 4)] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] [RegularModel Y ⊤] in
/-- The other direction. First refit, then pull back by the inverse. -/
private theorem exists_transportedBundle (he : Smooth ⊤ e) (hi : Smooth ⊤ e.symm)
    (hS : S.Regular ⊤) (hB : B.Regular ⊤) (hu : (S.pull e).SmoothBundleMap B.rotationBundle ⊤ (SpinGaugeGroup.rot ∘ u)) :
    ∃ C : Bundle Y SpinGaugeGroup, C.Regular ⊤ ∧ C.rotationBundle = S ∧ (C.pull e).SmoothBundleMap B ⊤ u := by
  have hu' : B.rotationBundle.SmoothBundleMap (S.pull e) ⊤ (SpinGaugeGroup.rot ∘ u⁻¹) := by
    rw [show SpinGaugeGroup.rot ∘ u⁻¹ = fun x => (SpinGaugeGroup.rot (u x))⁻¹ from funext fun x => map_inv _ _]
    exact hu.inv
  refine ⟨(B.fit (S.pull e) u⁻¹).pull e.symm, (hB.fit (hS.pull he) hu').pull hi, ?_, ?_⟩
  · rw [Bundle.rotationBundle_pull, Bundle.rotationBundle_fit, Bundle.pull_pull, Homeomorph.self_comp_symm, Bundle.pull_id]
  · rw [Bundle.pull_pull, Homeomorph.symm_comp_self, Bundle.pull_id]
    simpa only [Pi.inv_apply, inv_inv] using (hu'.fit hB (hS.pull he)).inv

variable [CompactSpace X] [ConnectedSpace X] [Boundaryless X]
  [CompactSpace Y] [ConnectedSpace Y] [Boundaryless Y]
  {o : Orientation X} {p : Orientation Y}

omit [ConnectedSpace X] [ConnectedSpace Y] in
private theorem charge_eq_of_pullback (he : Smooth ⊤ e) (ho : o.Regular) (hp : p.Regular)
    (hpos : o.PreservesOrientation p e) (hB : B.Regular ⊤) (hC : C.Regular ⊤) (hu : (C.pull e).SmoothBundleMap B ⊤ u) :
    charge o B.adjointGaugeBundle = charge p C.adjointGaugeBundle := by
  have hd : Module.finrank ℝ (Rn 4) = 4 := by simp
  rw [← charge_pull hd hd hp ho hC.adjointGaugeBundle he e.bijective hpos]
  exact (charge_eq_of_smoothBundleMap hd ho (hC.adjointGaugeBundle.pull he) hB.adjointGaugeBundle ((hu.push SpinGaugeGroup.adj).of_le le_top)).symm

omit [ConnectedSpace X] [ConnectedSpace Y] in
/-- The Sobolev endpoint condition pulls back by an orientation-preserving diffeomorphism,
using any isomorphism of rotation bundles to situate the pulled-back equation on
the desired rotation bundle. -/
public theorem SobolevEndpoint.pullback {r : Equation Y} {n : ℕ}
    (h : SobolevEndpoint p S r n) (hr : r.RegularBackground S) (ho : o.Regular) (hp : p.Regular)
    (hP : P.Regular ⊤) (hS : S.Regular ⊤)
    (he : Smooth ⊤ e) (hi : Smooth ⊤ e.symm) (hpos : o.PreservesOrientation p e)
    {a : X → SO4} (ha : (S.pull e).SmoothBundleMap P ⊤ a) :
    SobolevEndpoint o P ((r.pull e).frame (S.pull e) P a) n := by
  -- Choose a pointwise lift. Refit bundles to this lift as needed.
  obtain ⟨u, rfl⟩ : ∃ u : X → SpinGaugeGroup, SpinGaugeGroup.rot ∘ u = a :=
    ⟨SpinGaugeGroup.split ∘ a, funext fun _ => SpinGaugeGroup.rot_split _⟩
  constructor
  · obtain ⟨C, hCg, rfl, hc, hcC⟩ := h.counted
    obtain ⟨B, hBg, rfl, hu⟩ := exists_pullbackBundle he hP hCg.out ha
    have : Fact (B.Regular ⊤) := ⟨hBg⟩
    obtain ⟨i⟩ := Fredholm.Monopoles.exists_transport_iso hr he hi hu
    have hg := (hr.pull he (fun x => (hpos x trivial).isInvertible) hS).frame (hS.pull he) hP ha
    exact ⟨B, inferInstance, rfl, (charge_eq_of_pullback he ho hp hpos hBg hCg.out hu).trans hc,
      hcC.map hg i⟩
  · rintro B hBg rfl hc
    obtain ⟨C, hCg, rfl, hu⟩ := exists_transportedBundle he hi hS hBg.out ha
    rw [charge_eq_of_pullback he ho hp hpos hBg.out hCg hu] at hc
    have : Fact (C.Regular ⊤) := ⟨hCg⟩
    obtain ⟨i⟩ := Fredholm.Monopoles.exists_transport_iso hr he hi hu
    intro y hy
    obtain ⟨x, rfl⟩ := i.domainEquiv.surjective y
    apply h.noLowerSolutions C rfl hc x
    apply i.targetEquiv.injective
    rw [i.map_f, map_zero]
    exact hy

end Yamabe.RoundObstruction

end OAI

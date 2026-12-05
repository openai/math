module
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Manifolds.Orientation.Standard
public import OAI.Yamabe.RoundSphere.Transition
public import OAI.Yamabe.Clutching.ChernWeil
import OAI.Yamabe.Manifolds.Orientation.IntegralLinearity
import OAI.Yamabe.Manifolds.Orientation.EuclideanIntegral
import OAI.Yamabe.Clutching.Charge
import OAI.Yamabe.Clutching.GeneratingClutches

namespace OAI

set_option autoImplicit false
set_option maxSynthPendingDepth 8
public section

namespace Yamabe.Clutching
open Normalize

open Manifolds Monopole Set
open scoped Yamabe.NormedInstances

venue X E4
variable [CompactSpace X] [Boundaryless X]

theorem charge_of_clutch
    (o : Orientation X) (P : Bundle X AdjointGaugeGroup)
    (ho : o.Regular) (hP : P.Regular ⊤)
    (e : E4 → X) (e' : X → E4)
    (hei : Function.LeftInverse e' e)
    (he : Smooth ⊤ e) (he' : SmoothOn ⊤ e' (range e))
    (hop : IsOpen (range e))
    (hp : (Orientation.rn 4).PreservesOrientation o e)
    (f b : X → AdjointGaugeGroup)
    (hf : P.SmoothFrameOn ⊤ f {e 0}ᶜ)
    (hb : P.SmoothFrameOn ⊤ b (range e))
    (n : Fin 3 → ℤ)
    (h : ∀ x : E4, x ≠ 0 → b (e x) = f (e x) * AdjointGaugeGroup.proj (GaugeGroup.proj
      (CoveringGaugeGroup.mk (fun i => RoundSphere.unitQuaternion x ^ (-(n i))) 1))) :
    charge o P = ofTriple n := by
  obtain ⟨C, hC, hz, hi⟩ := (realized_triple n).insert hP hei he he' hop hf hb h
  funext i
  have hn : (-8 * Real.pi^2) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ Real.pi_ne_zero)
  apply mul_left_cancel₀ hn
  rw [charge_formula Rn.finrank ho hP (hC.of_le le_top),
    ← o.integralForm_subset_of_zero MeasurableSet.univ (subset_univ (range e))
      (fun y hy => hz y hy.2 i),
    hp.integralForm_range Rn.finrank Rn.finrank (he.of_le le_top) hei.injective,
    Orientation.integralForm_rn MeasurableSet.univ,
    MeasureTheory.setIntegral_univ]
  exact hi i

end Yamabe.Clutching

end
end OAI

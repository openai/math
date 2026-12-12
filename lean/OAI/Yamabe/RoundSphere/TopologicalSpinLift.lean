module

public import OAI.Yamabe.Clutching.NormalizedTransition
public import OAI.Yamabe.RoundSphere.TopologicalSphere
import OAI.Yamabe.Manifolds.Bundle.CoveringLift
import OAI.Yamabe.Monopole.SpinCover
import OAI.Yamabe.Manifolds.SmoothContraction
import OAI.Yamabe.Manifolds.BumpExistence

/-!
# A positively oriented chart and a spin lift

The complement of a point in a topological four-sphere admits a smooth contraction. This gives an
oriented chart for clutching and a lift of the rotation bundle to Spin(4).
-/

namespace OAI

namespace Yamabe.RoundSphere.TopologicalSphere

open Manifolds Monopole Clutching
open scoped Yamabe.NormedInstances

venue X E4
variable [Boundaryless X]

omit [MeasurableSpace X] [BorelSpace X] in
/-- On a topological sphere produce the two-set cover and a Spin lift. -/
public theorem exists_positiveChart_spinLift (hs : TopologicalSphere X) {o : Orientation X}
    (ho : o.Regular)
    {P : Bundle X SO4} (hP : P.Regular ⊤) :
    (∃ w : Classification.RadialChart X, w.Positive o) ∧
      (∃ S : Bundle X Spin4, S.Regular ⊤ ∧ S.spinRot = P) := by
  have := hs.nontrivial
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have := hs.puncture x
  obtain ⟨y₀, hy, h, hh, hm, h01⟩ := smooth_contraction ⊤
    (show IsOpen ({x}ᶜ : Set X) from isOpen_compl_singleton)
  obtain ⟨⟨e, e', rfl, hi, he, he', hop, hpos⟩, S, hS, hr⟩ :=
    hP.exists_lift_spherelike (by simp [E4]) Spin4.rot_isCover o ho
      (Fredholm.LinearOrientation.coordinateOrientation 4) x y₀ hy h hh hm h01
  exact ⟨⟨⟨e, e', hi, he, he', hop, _, hy, _, hh, hm, h01⟩, ho, hpos⟩, S, hS, hr⟩

end Yamabe.RoundSphere.TopologicalSphere

end OAI

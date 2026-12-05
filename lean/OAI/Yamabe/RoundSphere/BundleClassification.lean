module

public import OAI.Yamabe.RoundSphere.TopologicalSphere
public import OAI.Yamabe.Clutching.Classification
import OAI.Yamabe.Manifolds.Bundle.CoveringLift
import OAI.Yamabe.Manifolds.SmoothContraction
import OAI.Yamabe.Manifolds.BumpExistence
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.Bundle.Homotopy
import OAI.Yamabe.Monopole.SpinCover

namespace OAI

/-!
# Bundle classification on a topological sphere

For the contradiction we need bundle classification in a situation where
we have *hypothesized* a diffeomorphism to the standard sphere. Here we show
that in fact a homeomorphism suffices for the key steps for computing the
calibrated count.
Indeed `classify_chart` needs a positive chart, a smooth contraction of the
punctured manifold, and a Spin lift. All are available:

* by smoothing, the puncture (contractible) contracts smoothly;
* `Bundle.Regular.exists_lift_spherelike` then produces both chart and lift.
-/

set_option autoImplicit false

public section

namespace Yamabe.RoundSphere.TopologicalSphere

open Manifolds Monopole Clutching
open scoped Yamabe.NormedInstances

venue X E4
variable [Boundaryless X]

omit [MeasurableSpace X] [BorelSpace X] in
theorem frame_compl {G : Type} [Group G] [TopologicalSpace G] [Space G] [SmoothGroup G]
    (hs : TopologicalSphere X) (x : X) {B : Bundle X G} (hB : B.RegularOn ⊤ {x}ᶜ) :
    ∃ f, B.SmoothFrameOn ⊤ f {x}ᶜ := by
  have := hs.puncture x
  obtain ⟨y₀, hy, h, hh, hm, h01⟩ := smooth_contraction ⊤
    (show IsOpen ({x}ᶜ : Set X) from isOpen_compl_singleton)
  exact Bundle.frame_contractible (HereditarilyLindelofSpace.isLindelof _)
    hB hh hm hy (fun y hy ↦ (h01 y hy).1) (fun y hy ↦ (h01 y hy).2)

variable [CompactSpace X]

/-- Charge integrality, and uniqueness given rotation bundle and charge. -/
theorem classify (hs : TopologicalSphere X) (o : Orientation X) (ho : o.Regular)
    (B : Bundle X SpinGaugeGroup) (hB : B.Regular ⊤) :
    chargeLattice (charge o B.adjointGaugeBundle) ∧
      ∀ B' : Bundle X SpinGaugeGroup, B'.Regular ⊤ → B'.rotationBundle = B.rotationBundle →
        charge o B'.adjointGaugeBundle = charge o B.adjointGaugeBundle → ∃ g, B.Gauge B' ⊤ g := by
  have := hs.nontrivial
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have := hs.puncture x
  obtain ⟨y₀, hy, h, hh, hm, h01⟩ := smooth_contraction ⊤
    (show IsOpen ({x}ᶜ : Set X) from isOpen_compl_singleton)
  have hR : B.rotationBundle.Regular ⊤ := hB.push SpinGaugeGroup.rot
  obtain ⟨⟨e, e', rfl, hi, he, he', hop, hpos⟩, S, hS, hr⟩ :=
    hR.exists_lift_spherelike (by simp [E4]) Spin4.rot_isCover o ho
      (Fredholm.LinearOrientation.coordinateOrientation 4) x y₀ hy h hh hm h01
  obtain ⟨hgrid, uniq⟩ :=
    classify_chart o ho e e' hi he he' hop hpos y₀ hy h hh hm h01 S hS B hB hr.symm
  exact ⟨hgrid, fun B' hB' hR' hk ↦ uniq B' hB' (hR'.trans hr.symm) hk.symm⟩

end Yamabe.RoundSphere.TopologicalSphere

end

end OAI

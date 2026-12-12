module

public import OAI.Yamabe.RoundSphere.TopologicalSphere
public import OAI.Yamabe.Clutching.ChernWeil
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation
public import OAI.Yamabe.Manifolds.Bundle.LineSubbundle
public import OAI.Yamabe.Monopole.AdjointFactors
public import OAI.Yamabe.Manifolds.Bundle.Combined
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.RoundSphere.RadialSegments
import OAI.Yamabe.Clutching.EraseGauge
import OAI.Yamabe.RoundSphere.TopologicalSpinLift
import OAI.Yamabe.Manifolds.SmoothContraction
import OAI.Yamabe.Manifolds.BumpExistence
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.Bundle.Homotopy

/-!
Clutching over a punctured topological sphere classifies the combined bundles
by their rotation bundle and charge. A nonzero charge rules out a continuous
line field in the corresponding adjoint bundle.
-/

public section

namespace OAI.Yamabe.RoundSphere.TopologicalSphere

open Manifolds Monopole Clutching
open scoped Yamabe.NormedInstances

theorem simplyConnected {X : Type} [TopologicalSpace X] (h : TopologicalSphere X) :
    SimplyConnectedSpace X := by
  obtain ⟨e⟩ := h
  exact e.toHomotopyEquiv.simplyConnectedSpace_iff.mpr (sphere_simplyConnected (by simp))

theorem locallyPathConnected {X : Type} [TopologicalSpace X] (h : TopologicalSphere X) :
    LocallyPathConnectedSpace X := by
  obtain ⟨e⟩ := h
  have : LocallyPathConnectedSpace Yamabe.Sphere4 :=
    ChartedSpace.locallyPathConnectedSpace (H := Yamabe.Coord4) (M := _)
  exact e.isOpenEmbedding.locallyPathConnectedSpace

venue X E4
variable [Boundaryless X]

omit [MeasurableSpace X] [BorelSpace X] in
/-- On a topological four-sphere minus a point, any smooth principal bundle
has a smooth frame. Used in the argument for orientation preservation. -/
theorem frame_compl {G : Type} [Group G] [TopologicalSpace G] [Space G] [SmoothGroup G]
    (hs : TopologicalSphere X) (x : X) {B : Bundle X G} (hB : B.RegularOn ⊤ {x}ᶜ) :
    ∃ f, B.SmoothFrameOn ⊤ f {x}ᶜ := by
  have := hs.puncture x
  obtain ⟨y₀, hy, h, hh, hm, h01⟩ := smooth_contraction ⊤
    (show IsOpen ({x}ᶜ : Set X) from isOpen_compl_singleton)
  exact Bundle.frame_contractible (HereditarilyLindelofSpace.isLindelof _)
    hB hh hm hy (fun y hy ↦ (h01 y hy).1) (fun y hy ↦ (h01 y hy).2)

omit [MeasurableSpace X] [BorelSpace X] in
theorem exists_spin (hs : TopologicalSphere X) {o : Orientation X} (ho : o.Regular)
    {P : Bundle X SO4} (hP : P.Regular ⊤) :
    ∃ S : Bundle X Spin4, S.Regular ⊤ ∧ S.spinRot = P :=
  (exists_positiveChart_spinLift hs ho hP).2

variable [CompactSpace X]

/-- On a topological four-sphere, a combined structure's charge lies on the grid.
Moreover the rotation bundle and the charge determine the structure up to gauge. -/
theorem classify (hs : TopologicalSphere X) (o : Orientation X) (ho : o.Regular)
    (B : Bundle X SpinGaugeGroup) (hB : B.Regular ⊤) :
    chargeLattice (charge o B.adjointGaugeBundle) ∧
      ∀ B' : Bundle X SpinGaugeGroup, B'.Regular ⊤ → B'.rotationBundle = B.rotationBundle →
        charge o B'.adjointGaugeBundle = charge o B.adjointGaugeBundle → ∃ g, B.Gauge B' ⊤ g := by
  obtain ⟨⟨w, hp⟩, S, hS, hr⟩ := exists_positiveChart_spinLift hs ho (hB.push SpinGaugeGroup.rot)
  obtain ⟨hgrid, uniq⟩ := Classification.classify hp hS hB hr.symm
  exact ⟨hgrid, fun B' hB' hR' hk ↦ uniq B' hB' (hR'.trans hr.symm) hk.symm⟩

/-- No continuous line field in the adjoint bundle of a simple node
when the corresponding charge is nonzero. -/
theorem noLine {o : Orientation X} {B : Bundle X SpinGaugeGroup} (hs : TopologicalSphere X)
    (ho : o.Regular) (hB : B.Regular ⊤)
    (i : Fin 3) (hk : charge o B.adjointGaugeBundle (some i) ≠ 0) :
    ¬ (B.push (SpinGaugeGroup.adNode i)).HasLineSubbundle := by
  intro hl
  obtain ⟨⟨w, hp⟩, S, hS, hr⟩ := exists_positiveChart_spinLift hs ho (hB.push SpinGaugeGroup.rot)
  obtain ⟨n, h⟩ := Classification.tagged w hS hB hr.symm
  apply hk
  rw [h.charge_eq hp hB, ofTriple_some, h.eq_zero hp hB i hl, Int.cast_zero]

end OAI.Yamabe.RoundSphere.TopologicalSphere

end

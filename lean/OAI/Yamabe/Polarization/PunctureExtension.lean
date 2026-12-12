module

public import OAI.Yamabe.Polarization.Basic
public import OAI.Yamabe.Polarization.Reference
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Rn.Coordinates
import OAI.Yamabe.Polarization.FrameChange
import OAI.Yamabe.Polarization.OrbitContraction
import OAI.Yamabe.Polarization.PuncturedBall
import OAI.Yamabe.Manifolds.SmoothGroupHom.CoveringHom
import OAI.Yamabe.Manifolds.BumpExistence
import OAI.Yamabe.Manifolds.Bundle.Basic

/-!
Lifting the transition function near a puncture and contracting the orbit of the reference
structure extends the polarization across the puncture.
-/

namespace OAI

namespace Yamabe.Polarization
open Manifolds Monopole Index.GaugeSign Filter Set Topology
open scoped Yamabe.NormedInstances

private theorem lift_transition {X : Type} [TopologicalSpace X] [Space X]
    {t : Set X} [SimplyConnectedSpace t] [LocallyPathConnectedSpace t]
    {g : X → SpinGaugeGroup} (hg : SmoothOn ⊤ g t) :
    ∃ u : X → Spin4 × CoveringGaugeGroup, SmoothOn ⊤ u t ∧
      ∀ y, SpinGaugeGroup.proj ((u y).1, GaugeGroup.proj (u y).2) = g y := by
  let p := SpinGaugeGroup.proj.comp ((SmoothGroupHom.id Spin4).prodMap GaugeGroup.proj)
  have hp : p.IsCover := .of_smoothCover <| SpinGaugeGroup.proj_smoothCover.comp <|
    (SmoothCover.refl Spin4).prodMap GaugeGroup.proj_smoothCover
  exact hp.exists_lift_on hg

venue X E4
omit [MeasurableSpace X] [BorelSpace X]
variable [Boundaryless X]

/-- Extend the standard J of the punctured frame to all of X,
allowing modification in the given neighborhood `s` of the puncture. -/
public theorem extend_across_puncture
    {x : X} {B : Bundle X SpinGaugeGroup} (hB : B.Regular ⊤)
    {f : X → SpinGaugeGroup} (hf : B.SmoothFrameOn ⊤ f {x}ᶜ) {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ P, IsPolarization B P ∧ ∀ y, y ∉ s → P y = changeFrame (f y) reference := by
  let g := B.frame x
  obtain ⟨w, he, he0, ow, hsc, hl⟩ := exists_small_ball (hB x).eventually_frame
  obtain ⟨χ, hχ, hsupp, hχ1, -⟩ := HasSmoothBumps.bump (n := ⊤) (inter_mem hs he0)

  let t := w ∩ {x}ᶜ
  have : SimplyConnectedSpace t := hsc
  have : LocallyPathConnectedSpace t := hl
  have ot : IsOpen t := ow.inter isOpen_compl_singleton
  have htr : SmoothOn ⊤ (fun y => (g y)⁻¹ * f y) t :=
    fun _ hy => (Bundle.SmoothFrameAt.inv_mul (he hy.1) (hf.smoothFrameAt (compl_singleton_mem_nhds hy.2))).smoothWithin
  obtain ⟨u, hu, hpr⟩ := lift_transition htr
  obtain ⟨H, hH, hj, h0, h1⟩ := reference_orbit_nullhomotopic

  let v y := H (χ y, u y)
  let P y := changeFrame (g y) (v y)
  have off (y) (hy : χ y = 0) : P y = changeFrame (f y) reference := by
    simp only [P, v, hy, h0, hpr, ← changeFrame_mul, mul_inv_cancel_left]
  have hv (y) (hy : y ∈ w) : SmoothAt ⊤ v y := by
    obtain rfl | h := eq_or_ne x y
    · have hc : SmoothAt ⊤ (fun _ => reference) x := smoothAt_const
      exact hc.congr_of_eventuallyEq (hχ1.mono (fun z hz => by simp [v, hz, h1]))
    · exact hH.comp_smoothAt ((hχ y).prodMk (hu.smoothAt (ot.mem_nhds ⟨hy, h.symm⟩)))

  refine ⟨P, IsPolarization.of_frame (fun y => IsFiberPolarization.changeFrame (hj _) _) (fun y => ?_), fun y hy => ?_⟩
  · by_cases hy : y ∈ w
    · have hg : SmoothAt ⊤ (fun z => (B.frame y z)⁻¹ * g z) y := he hy
      exact (smoothAt_changeFrame hg (hv y hy)).congr_of_eventuallyEq
        (Eventually.of_forall fun z => (changeFrame_mul ..).symm)
    · have hn : y ≠ x := by rintro rfl; exact hy (mem_of_mem_nhds he0)
      have hf' : SmoothAt ⊤ (fun z => (B.frame y z)⁻¹ * f z) y := hf.smoothFrameAt (compl_singleton_mem_nhds hn)
      refine (smoothAt_changeFrame hf' (show SmoothAt ⊤ (fun _ => reference) y from smoothAt_const)).congr_of_eventuallyEq ?_
      have hys : y ∉ tsupport χ := fun hm => hy (hsupp hm).2
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hys] with z hz
      rw [off z hz, changeFrame_mul]
  · exact off y (image_eq_zero_of_notMem_tsupport (fun hm => hy (hsupp hm).1))

end Yamabe.Polarization

end OAI

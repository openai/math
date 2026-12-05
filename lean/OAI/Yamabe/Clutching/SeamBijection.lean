module
public import OAI.Yamabe.Clutching.MarkedFilling
public import OAI.Yamabe.Manifolds.Model
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import OAI.Yamabe.Clutching.BackgroundGluing
import OAI.Yamabe.Clutching.FrameExtension
import OAI.Yamabe.Clutching.GaugeEquivalence
import OAI.Yamabe.Manifolds.Lie.Model
import OAI.Yamabe.Manifolds.ExtensionGlobal
import OAI.Yamabe.Manifolds.Bundle.Homotopy
import OAI.Yamabe.Manifolds.ChartCalculus
import OAI.Yamabe.Manifolds.BumpExistence
import OAI.Yamabe.Monopole.SpinGaugeLie

namespace OAI

public section

set_option maxSynthPendingDepth 8

namespace Yamabe.Clutching.MarkedFillings

open SeamGluing

open Yamabe.Manifolds Yamabe.Monopole

variable {E D X Y : Type} [TopologicalSpace E] [Space E] [TopologicalSpace D] [Space D]
variable [TopologicalSpace X] [Space X] [TopologicalSpace Y] [Space Y]
variable {g : Glue E D X Y} {Q : BundleGluing E D X Y SO4}
variable {cap : FramedBundle D Y SpinGaugeGroup} {s s' : FramedBundle E Y SpinGaugeGroup}
variable {B B' : Bundle X SpinGaugeGroup} {v v' : D → SpinGaugeGroup}

private theorem sec : ExtendedFrame SpinGaugeGroup.rot SpinGaugeGroup.split :=
  ⟨SpinGaugeGroup.rot_split, map_one _, SpinGaugeGroup.split.smooth⟩

/-- A filling can be transported to any smoothly isomorphic closed bundle. -/
theorem Fits.rebase (h : Fits g Q cap s B v) (hg : g.Regular)
    (hB' : ClosedBundle Q.whole.bundle B')
    {u : X → SpinGaugeGroup} (hu : B.Gauge B' ⊤ u) :
    Fits g Q cap s B' (fun d => v d * (u (g.right d))⁻¹) := by
  obtain ⟨P,hp,rfl,rfl,rfl,rfl⟩ := h
  obtain ⟨P',ho,hr,hl,hc,hw,hv⟩ := rebase_over hg hp.compatible hp.rot hB'.regular_bundle hB'.rot hu.1 hu.2
  exact ⟨P', ⟨ho,hr⟩, hl,hc,hw,hv⟩

/-- Every exterior sector representative fills. -/
theorem GluingData.fill (h : GluingData g Q cap) (hs : SectorBundle g.leftTube Q.left s) :
    ∃ B v, Fits g Q cap s B v := by
  obtain ⟨P,ho,hr,hl,hc⟩ := exists_glue_over h.glue_ok sec h.background_compatible
    hs.compatible h.cap_ok.compatible hs.rot h.cap_ok.rot
  exact ⟨_,_,P,⟨ho,hr⟩,hl,hc,rfl,rfl⟩

variable [CompactSpace Y]

/-- Every marked closure comes from filling. -/
theorem GluingData.unfill (h : GluingData g Q cap)
    {F : Type} [Model Y F] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [RegularModel Y ⊤] [Unparameterized Y] [T2Space Y]
    [SecondCountableTopology Y]
    (hB : ClosedBundle Q.whole.bundle B) (hv : IsMark g.right Q.identifyRight B v) :
    ∃ s, Fits g Q cap s B v := by
  have hsm : (B.pull g.right).SmoothBundleMap cap.bundle ⊤ v := by rw [h.cap_triv]; exact hv.sm
  obtain ⟨P,ho,hr,hc,hw,hv⟩ := exists_glue_of_right_unframed h.glue_ok sec h.background_compatible
    h.cap_ok.compatible h.cap_ok.rot hB.regular_bundle hB.rot hsm (funext hv.rot) (by
      intro T f hT hf
      refine extend_by_homotopy (fun F hF => hF.extend_Ici) T hf ?_
      intro H hs hm
      exact Bundle.pull_homotopy (HereditarilyLindelofSpace.isLindelof _) hT hs hm)
  exact ⟨_,P,⟨ho,hr⟩,rfl,hc,hw,hv⟩

open scoped LieCharts in
/-- Filling respects and reflects equivalence. -/
theorem GluingData.same_iff (h : GluingData g Q cap)
    {XD : Type} [Model X XD] [NormedAddCommGroup XD] [NormedSpace ℝ XD]
    [RegularModel X ⊤] [Unparameterized X] [T2Space X] [LocallyCompactSpace X]
    {EquationFiber : Type} [Model D EquationFiber] [NormedAddCommGroup EquationFiber] [NormedSpace ℝ EquationFiber]
    [RegularModel D ⊤] [Unparameterized D] [T2Space D] [LocallyCompactSpace D]
    (h1 : Fits g Q cap s B v) (h2 : Fits g Q cap s' B' v') :
    EquivalentMarkings g.right B v B' v' ↔ EquivalentSectors g.leftTube s s' := by
  obtain ⟨P,hp,rfl,c,rfl,rfl⟩ := h1
  obtain ⟨P',hp',rfl,c',rfl,rfl⟩ := h2
  have triv : P.right.bundle = 1 := by rw [c, h.cap_triv]
  have caps := c.trans c'.symm
  have rot := hp.rot.trans hp'.rot.symm
  constructor
  · rintro ⟨f,hf,hn⟩
    exact whole_left hp.compatible hp'.compatible caps triv SpinGaugeGroup.rot rot h.glue_ok hf hn
  · rintro ⟨k,hk,hn⟩
    exact left_whole hp.compatible hp'.compatible caps triv SpinGaugeGroup.rot rot h.glue_ok
      sec.sm.continuous sec.proj hk hn

end Yamabe.Clutching.MarkedFillings

end
end OAI

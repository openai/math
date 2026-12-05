module

public import OAI.Yamabe.Monopole.AlmostKahlerValid
public import OAI.Yamabe.Manifolds.Riemannian.Families
import OAI.Yamabe.Monopole.AlmostKahlerTorsion
import OAI.Yamabe.Manifolds.Orientation.Basic
import OAI.Yamabe.Manifolds.Riemannian.SmoothFamilies
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.FormWedge
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Manifolds.SmoothWithin.TangentMap
import OAI.Yamabe.Manifolds.Smooth.Operations
import OAI.Yamabe.Manifolds.Bundle.Bundle

namespace OAI

/-! Good metric, orientation. Continuity of torsion. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public section
namespace Yamabe.Monopole.TwistedAlmostKahler
open Manifolds Manifolds.Bundle
open Filter Topology
open scoped Yamabe.NormedInstances

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [RegularModel X ⊤]
    {x : X}

section Static
variable {o : Orientation X} {g : Riemannian X} {a : X → TwistedAlmostKahler E} {e : Solder X E4} {α : Form X ℝ 1}

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem Presents.goodA (h : Presents o g a e α x) : e.RegularAt 1 ⊤ x :=
  ⟨h.theta, (h.local_match.mono fun _ hm => hm.inv).filter_mono nhdsWithin_le_nhds⟩

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem Valid.finrank (h : Valid o g a x) : Module.finrank ℝ E = 4 := by
  obtain ⟨_,_,hp⟩ := h
  obtain ⟨u,_⟩ := hp.inv
  exact u.toLinearEquiv.finrank_eq.trans finrank_euclideanSpace_fin

omit [RegularModel X ⊤] in
theorem Valid.metric (h : Valid o g a x) : g.SmoothMetricAt ⊤ x := by
  obtain ⟨_,_,hp⟩ := h
  apply (Solder.RegularWithin.metric_one hp.goodA).congr_of_eventuallyEq_insert
  exact (hp.local_match.mono fun _ hm => hm.metric).filter_mono nhdsWithin_le_nhds

theorem Valid.orient (h : Valid o g a x) : o.RegularWithin Set.univ x := by
  obtain ⟨e,_,hp⟩ := h
  have hv : e.orient.RegularWithin Set.univ x :=
    Orientation.regularWithin_ofCLM _ (hp.theta.of_le le_top) hp.inv.bijective
  exact hv.congr ((hp.local_match.mono fun _ hm => hm.orient).filter_mono nhdsWithin_le_nhds)
    hp.orient

omit [FiniteDimensional ℝ E] in
private theorem Presents.va_bare (h : Presents o g a e α x) :
    ((1 : VectorBundle X ℂ).forms 3).SmoothSectionAt ⊤ (bare e α) x := by
  have hd := SmoothSectionAt.exteriorDerivative (n := ⊤) (h.va_beta.of_le le_top)
  apply hd.add
  let im := ContinuousLinearMap.mul ℝ ℂ Complex.I
  exact ((h.alpha.smoothSectionWithin (s := Set.univ)).alternatingTensors_scalarWedge h.va_beta).alternatingTensors_map_one
    (smoothWithin_const (y := im))

omit [FiniteDimensional ℝ E] in
private theorem Presents.va_weighted (h : Presents o g a e α x) :
    ((1 : VectorBundle X ℂ).forms 3).SmoothSectionAt ⊤ (weighted e α (fun y => (a y).q)) x := by
  have hd := h.q.smoothSectionAt_diff (m := ⊤) le_top
  rw [tangentBundle_self, pull_one] at hd
  have hl : ((1 : VectorBundle X ℝ).forms 1).SmoothSectionWithin ⊤ (logDiff fun y => (a y).q) Set.univ x :=
    (SmoothSectionWithin.smul (h.q.inv h.pos.ne').smoothWithin (hd.smoothSectionWithin (s := Set.univ)).alternatingTensors_of1 :)
  rw [SmoothSectionAt]
  have hw := hl.alternatingTensors_scalarWedge h.va_beta.smoothSectionWithin
  change ((tangentBundle X).alternatingTensors _ 3).SmoothSectionWithin _ _ _ _ at hw
  apply (h.va_bare.smoothSectionWithin (s := Set.univ)).add
  exact hw

omit [RegularModel X ⊤] in
private theorem Presents.cts_wedgeCoefficients (h : Presents o g a e α x) {N : Form X ℂ 3}
    (hN : ((1 : VectorBundle X ℂ).forms 3).SmoothSectionAt ⊤ N x) :
    ContinuousAt (fun y => wedgeCoefficients (e y) (N y)) x := by
  have hf (i) : (tangentBundle X).SmoothSectionWithin ⊤ (fun y => frame (e y) i) Set.univ x :=
    (h.theta.clm_inverse h.inv).clm_apply (smoothSectionAt_one.mpr (smoothAt_const (y := E4.basis i)))
  have hc : ContinuousAt
      (fun y i => -Alternating.scalarWedge (co (e y) i) (N y) (frame (e y))) x := by
    refine continuousAt_pi.mpr fun i => ?_
    have he := ((((h.va_co i).smoothSectionWithin.alternatingTensors_scalarWedge hN.smoothSectionWithin).alternatingTensors_apply (v := fun y => frame (e y)) hf).neg)
    exact (smoothSectionAt_one.mp he).continuousAt
  exact (PiLp.continuous_toLp _ _).continuousAt.comp hc

theorem Valid.continuousAt_bare (h : Valid o g a x) :
    ContinuousAt (fun y => (torsion (g y) (a y)).bare) x := by
  obtain ⟨_,_,hp⟩ := h
  refine (hp.cts_wedgeCoefficients hp.va_bare).norm.congr ?_
  filter_upwards [hp.eventually] with _ hm
  exact congrArg Torsion.bare hm.represents.torsion_eq.symm

theorem Valid.continuousAt_norm (h : Valid o g a x) :
    ContinuousAt (fun y => (torsion (g y) (a y)).norm) x := by
  obtain ⟨_,_,hp⟩ := h
  refine (hp.cts_wedgeCoefficients hp.va_weighted).norm.congr ?_
  filter_upwards [hp.eventually] with _ hm
  exact congrArg Torsion.norm hm.represents.torsion_eq.symm

theorem Valid.continuousAt_p (h : Valid o g a x) :
    ContinuousAt (fun y => (torsion (g y) (a y)).p) x := by
  obtain ⟨_,_,hp⟩ := h
  refine (Calibration.continuous_short.continuousAt.comp (hp.cts_wedgeCoefficients hp.va_weighted)).congr ?_
  filter_upwards [hp.eventually] with _ hm
  exact congrArg Torsion.p hm.represents.torsion_eq.symm

end Static

variable {S : Type} [TopologicalSpace S] [Space S] {s : S}
variable {o : Orientation X} {g : S → Riemannian X} {a : S → X → TwistedAlmostKahler E}
    {e : S → Solder X E4} {α : S → Form X ℝ 1}

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem FramePresentation.goodFamA (h : FramePresentation o g a e α s x) :
    Solder.RegularFamilyAt 1 ⊤ e s x :=
  ⟨h.theta, (h.local_match.mono fun _ hm => hm.inv).filter_mono nhdsWithin_le_nhds⟩

omit [RegularModel X ⊤] in
theorem FrameValidity.metric (h : FrameValidity o g a s x) : Riemannian.MetricFamilyAt ⊤ g s x := by
  obtain ⟨_,_,hp⟩ := h
  apply (Solder.RegularFamilyWithin.metric_one hp.goodFamA).congr_of_eventuallyEq_insert
  exact (hp.local_match.mono fun _ hm => hm.metric).filter_mono nhdsWithin_le_nhds

end Yamabe.Monopole.TwistedAlmostKahler

end
end OAI

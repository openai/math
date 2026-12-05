module

public import OAI.Yamabe.Monopole.BackgroundDefs
public import OAI.Yamabe.Monopole.OrdinaryEquation
import OAI.Yamabe.Manifolds.Bundle.ConnectionRegularity
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.Solder.SolderConnection
import OAI.Yamabe.Monopole.PrescriptionPullback
import OAI.Yamabe.Monopole.SpinFull
import OAI.Yamabe.Monopole.GaugeActions

namespace OAI

/-!
# Good monopole background coefficients
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public section

namespace Yamabe.Monopole

open Yamabe.Manifolds Set Filter
open scoped Yamabe.NormedInstances Topology

namespace Equation

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [RegularModel X ⊤] [FiniteDimensional ℝ E]
variable {P : Bundle X SO4} {q r : Equation X} {θ θ' : Solder X E4} {s t : Set X} {x : X}

omit [FiniteDimensional ℝ E] in
theorem RegularBackgroundOn.mono (hq : q.RegularBackgroundOn P t) (hst : s ⊆ t)
    (hP : P.RegularOn ⊤ t) (hs : UniqueDiffOnLeaves s) (ht : UniqueDiffOnLeaves t) :
    q.RegularBackgroundOn P s :=
  ⟨hq.solder.mono hst, hq.alpha.mono hs ht hst (hP.of_le le_top), hq.prescription.mono hst⟩

omit [FiniteDimensional ℝ E] in
theorem RegularBackground.goodOn (hq : q.RegularBackground P)
    (hP : P.Regular ⊤) (hs : UniqueDiffOnLeaves s) :
    q.RegularBackgroundOn P s :=
  hq.mono (subset_univ _) hP.regularOn hs uniqueDiffOnLeaves_univ

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
theorem RegularBackgroundOn.congr (hq : q.RegularBackgroundOn P s) (h : r.AgreesOn q s) :
    r.RegularBackgroundOn P s :=
  ⟨fun x hx =>
      (hq.solder x hx).congr_of_eventuallyEq_of_mem h.theta.eventuallyEq_nhdsWithin hx,
   hq.alpha.congr h.alpha, hq.prescription.congr h.prescription⟩

omit [FiniteDimensional ℝ E] in
theorem goodOn_of_locally
    (hloc : ∀ x ∈ s, ∃ u, x ∈ u ∧ IsOpen u ∧ q.RegularBackgroundOn P (s ∩ u)) :
    q.RegularBackgroundOn P s := by
  constructor
  · intro x hx
    obtain ⟨u, hx', ho, hq⟩ := hloc x hx
    exact (hq.solder x ⟨hx, hx'⟩).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ (ho.mem_nhds hx'))
  · intro x hx
    obtain ⟨u, hx', ho, hq⟩ := hloc x hx
    have e : (s ∩ u : Set X) =ᶠ[𝓝 x] s := inter_eventuallyEqSet_left.mpr
      (mem_of_superset (ho.mem_nhds hx') fun _ hy _ => hy)
    exact (Bundle.smoothConnectionWithin_congr_set e).mp (hq.alpha x ⟨hx, hx'⟩)
  · apply Prescription.SmoothEquivariantOn.of_locally
    intro x hx
    obtain ⟨u, hx', ho, hq⟩ := hloc x hx
    exact ⟨s ∩ u, inter_mem_nhdsWithin _ (ho.mem_nhds hx'), hq.prescription⟩

omit [RegularModel X ⊤] in
theorem RegularBackgroundOn.metric (hq : q.RegularBackgroundOn P s)
    (_hP : P.RegularOn ⊤ s) (_hs : UniqueDiffOnLeaves s) :
    q.metric.SmoothMetricOn ⊤ s :=
  fun x hx => (hq.solder x hx).metric

theorem RegularBackground.metric (hq : q.RegularBackground P) (hP : P.Regular ⊤) :
    q.metric.SmoothMetric ⊤ :=
  fun x => RegularBackgroundOn.metric hq hP.regularOn uniqueDiffOnLeaves_univ x (mem_univ x)

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
theorem RegularBackgroundOn.differentiable_prescription (hq : q.RegularBackgroundOn P s)
    (_hP : P.RegularOn ⊤ s) (hx : x ∈ s) : Differentiable ℝ (q.prescription x) :=
  (hq.prescription.fiber_smooth hx).contDiff.differentiable (by simp)

theorem goodOn_ordinaryW (hP : P.RegularOn ⊤ s) (hθ : P.SmoothSolderOn ⊤ θ s)
    (hs : UniqueDiffOnLeaves s) :
    (ordinaryW P θ s).RegularBackgroundOn P s := by
  refine ⟨hθ, fun x hx => ?_, ?_⟩
  · exact Solder.RegularWithin.smoothConnectionWithin_leviCivitaWithin ⊤ (hθ x hx) SO4.full hx hs (hP x hx)
  · exact Prescription.SmoothEquivariantOn.const SpinGaugeGroup.moment_pos (.of_contDiff Spinor.contDiff_moment)

theorem good_ordinary (hP : P.Regular ⊤) (hθ : P.SmoothSolder ⊤ θ) :
    (ordinary P θ).RegularBackground P :=
  goodOn_ordinaryW hP.regularOn (fun x _ => hθ x) uniqueDiffOnLeaves_univ

theorem ordinaryW_mono (_hP : P.RegularOn ⊤ t) (hθ : P.SmoothSolderOn ⊤ θ t)
    (hst : s ⊆ t) (hs : UniqueDiffOnLeaves s) (ht : UniqueDiffOnLeaves t) :
    (ordinaryW P θ s).AgreesOn (ordinaryW P θ t) s := by
  refine ⟨fun _ _ => rfl, fun x hx => ?_, fun _ _ => rfl⟩
  exact Solder.leviCivitaWithin_mono hx hs ht (mem_of_superset self_mem_nhdsWithin hst)
    ((hθ x (hst hx)).of_le le_top)

omit [FiniteDimensional ℝ E] in
theorem ordinaryW_congr (h : EqOn θ θ' s) :
    (ordinaryW P θ s).AgreesOn (ordinaryW P θ' s) s :=
  ⟨h, fun _ hx => Solder.leviCivitaWithin_congr hx .rfl h.eventuallyEq_nhdsWithin, fun _ _ => rfl⟩

end Equation
end Yamabe.Monopole

end
end OAI

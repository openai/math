module

public import OAI.Yamabe.TorusCap.ChamberDegree.RowWeakConditions
import OAI.Yamabe.TorusCap.CollarGauge.GaugeParallelIdentities
import OAI.Analysis.Fredholm.IndexAlgebra
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace OAI

/-!
# Flag request

In addition to the weak row, we test for vanishing of certain
soft coordinates (`wLow`, `zLow`). Equivariant now just for the
maximal torus.
-/

set_option autoImplicit false

public section
noncomputable section

open ContinuousLinearMap
open Yamabe.Manifolds Yamabe.Gauge Yamabe.Monopole

namespace Yamabe.TorusCap.ChamberDegree
open Chambers LowModes

variable (c : Chamber) (t : TorusAngles)

abbrev FlagD := WeakBoundaryTarget t × LowSpinor c t × LowTransverse t

abbrev flagBoundaryTarget : BoundaryTarget torusSubgroup where
  Target := FlagD c t
  representation := ((weakBoundaryTarget t).representation.pull (CentralizerGroup.incl (Finset.empty_subset _))).prod
    ((lowSpinorRepresentation c t).prod (lowTransverseRepresentation t))

def flagLin : TangentialTrace →L[ℝ] FlagD c t :=
  (weakLin t).prod
    ((wLow c t ∘L (spinorSpace t).subtypeL ∘L TangentialTrace.spinorProjection t).prod
      (zLow t ∘L (transverseSpace t).subtypeL ∘L TangentialTrace.transverseProjection t))

theorem flagLin_apply (u : TangentialTrace) :
    flagLin c t u = (weakLin t u, wLow c t (TangentialTrace.spinorProjection t u), zLow t (TangentialTrace.transverseProjection t u)) := by rfl

@[expose] def flagRow (u : TangentialTrace) : FlagD c t :=
  flagLin c t (u - referenceTrace t)

theorem flagRow_apply (u : TangentialTrace) :
    flagRow c t u =
    (weakRow t u, wLow c t (TangentialTrace.spinorProjection t (u - referenceTrace t)), zLow t (TangentialTrace.transverseProjection t (u - referenceTrace t))) :=
  flagLin_apply ..

theorem flagLin_equiv (g : CentralizerGroup ∅) (u : TangentialTrace) :
    flagLin c t (traceGaugeAction.lin (torusInclusion g) u) = (flagBoundaryTarget c t).representation.lin g (flagLin c t u) := by
  rw [← parallelInclusion_incl t, flagLin_apply, weakLin_equiv, TangentialTrace.spinorProjection_equiv, TangentialTrace.transverseProjection_equiv,
    wLow_equiv, zLow_equiv, flagLin_apply]
  rfl

theorem valid_flag : (flagBoundaryTarget c t).Valid (flagRow c t) where
  contDiff := (flagLin c t).contDiff.comp (contDiff_id.sub contDiff_const)
  equiv g u :=
    (congrArg (flagLin c t) (torusInclusion_act_sub t g u)).trans (flagLin_equiv ..)

theorem fderiv_flagRow (u : TangentialTrace) : fderiv ℝ (flagRow c t) u = flagLin c t := by
  unfold flagRow
  simp only [map_sub]
  rw [fderiv_sub_const, (flagLin c t).fderiv]

theorem flagLin_weakIncl (v : WeakBoundaryTarget t) :
    flagLin c t (weakIncl t v) = (v, 0, 0) := by
  rw [flagLin_apply, weakLin_weakIncl]
  simp

theorem adm_flag : (incoming t).Admissible (flagRow c t) := by
  intro u
  change ((fderiv ℝ (flagRow c t) u) ∘L weakIncl t).IsFredholm
  rw [fderiv_flagRow,
      show flagLin c t ∘L weakIncl t = inl ℝ (WeakBoundaryTarget t) (LowSpinor c t × LowTransverse t)
      from ContinuousLinearMap.ext (flagLin_weakIncl c t)]
  exact isFredholm_inl

def flagIncl : FlagD c t →L[ℝ] TangentialTrace :=
  let w := fst ℝ (WeakBoundaryTarget t) (LowSpinor c t × LowTransverse t)
  let s := snd ℝ (WeakBoundaryTarget t) (LowSpinor c t × LowTransverse t)
  TangentialTrace.mkL t 0 (fst ℝ _ _ ∘L w)
    (fst ℝ _ _ ∘L snd ℝ _ _ ∘L w)
    (snd ℝ _ _ ∘L snd ℝ _ _ ∘L w)
    (transverseLift t ∘L snd ℝ _ _ ∘L s)
    (spinorLift c t ∘L fst ℝ _ _ ∘L s)

theorem flagIncl_apply (v : FlagD c t) :
    flagIncl c t v =
      TangentialTrace.mk t 0 v.1.1 v.1.2.1 v.1.2.2 (transverseLift t v.2.2) (spinorLift c t v.2.1) := by
  unfold flagIncl
  dsimp only
  rw [TangentialTrace.mkL_apply]
  rfl

theorem flagLin_flagIncl (v : FlagD c t) :
    flagLin c t (flagIncl c t v) = v := by simp [flagLin_apply, flagIncl_apply]

theorem flagBoundaryTarget_lin (g : CentralizerGroup ∅) (v : FlagD c t) :
    let h := CentralizerGroup.incl (Finset.empty_subset t.roots) g
    (flagBoundaryTarget c t).representation.lin g v =
      (((TangentialTrace.negRep t).lin h v.1.1, (TangentialTrace.longitudinalRep t).lin h v.1.2.1, (axialRepresentation t).lin h v.1.2.2),
       (lowSpinorRepresentation c t).lin g v.2.1, (lowTransverseRepresentation t).lin g v.2.2) := by rfl

theorem flagIncl_equiv (g : CentralizerGroup ∅) (v : FlagD c t) :
    flagIncl c t ((flagBoundaryTarget c t).representation.lin g v) = traceGaugeAction.lin (torusInclusion g) (flagIncl c t v) := by
  rw [← parallelInclusion_incl t, flagIncl_apply, flagIncl_apply, ← TangentialTrace.mk_equiv]
  rw [flagBoundaryTarget_lin]
  simp only [spinorLift_equiv, transverseLift_equiv, map_zero]

/-- Chamber degree row composed (in reverse order) with its right inverse.
A continuous family even though the targets may jump. -/
@[expose] def reject : TangentialTrace →L[ℝ] TangentialTrace :=
  flagIncl c t ∘L flagLin c t

theorem reject_eq : reject c t = TangentialTrace.reject t (rejZ t) (rejW c t) := by
  apply ContinuousLinearMap.ext
  intro u
  simp only [reject, comp_apply, flagIncl_apply, flagLin_apply, weakLin_apply,
    TangentialTrace.reject_apply, rejZ_apply, rejW_apply]

theorem reject_equiv (g : CentralizerGroup ∅) (u : TangentialTrace) :
    reject c t (traceGaugeAction.lin (torusInclusion g) u) = traceGaugeAction.lin (torusInclusion g) (reject c t u) := by
  unfold reject
  rw [comp_apply, comp_apply, flagLin_equiv, flagIncl_equiv]

theorem flagRow_eq_zero_iff (u : TangentialTrace) :
    flagRow c t u = 0 ↔ reject c t (u - referenceTrace t) = 0 := by
  change flagRow c t u = 0 ↔ flagIncl c t (flagRow c t u) = 0
  constructor
  · intro h
    rw [h, map_zero]
  · intro h
    rw [← flagLin_flagIncl c t (flagRow c t u), h, map_zero]

end Yamabe.TorusCap.ChamberDegree

end

end

end OAI

module
public import OAI.Yamabe.TorusCap.Cigar.TransmissionData
public import OAI.Yamabe.TorusCap.Boundary.CuttingData

namespace OAI

/-! At h = 1 the row records exactly tangential jump and slice fixing. -/

set_option autoImplicit false

noncomputable section

open scoped Topology ContDiff
open Filter
open Yamabe.Manifolds Yamabe.Gauge Yamabe.Monopole

namespace Yamabe.TorusCap.Cigar

open Yamabe.TorusCap.Boundary

variable (t : TorusAngles)

private abbrev TransmissionTarget := ChamberDegree.WeakBoundaryTarget t × IncomingTrace t

open ContinuousLinearMap in
/-- Cokernel map on the row target: recover the jump. -/
private def diff : TransmissionTarget t →L[ℝ] TangentialTrace :=
  (ChamberDegree.weakIncl t) ∘L fst ℝ _ _ - incl t ∘L snd ℝ _ _

private theorem diff_apply (y : TransmissionTarget t) :
    diff t y = ChamberDegree.weakIncl t y.1 - incl t y.2 := rfl

open ContinuousLinearMap in
/-- Duplicate longitudinal entry into both slots. -/
private def dup : TangentialTrace.longitudinal t →L[ℝ] TransmissionTarget t :=
  (inr ℝ _ _ ∘L inl ℝ _ _).prod (inr ℝ _ _ ∘L inl ℝ _ _)

private theorem dup_apply (b : TangentialTrace.longitudinal t) :
    dup t b = ((0,b,0), (0,b,0)) := rfl

private theorem dup_injective :
    Function.Injective (dup t) := by
  intro x y h
  exact congrArg (fun p : TransmissionTarget t => p.1.2.1) h

private theorem exact_at (y : TransmissionTarget t) :
    diff t y = 0 ↔ ∃ b, dup t b = y := by
  constructor
  · rw [diff_apply, sub_eq_zero]
    rintro h
    have hh := congrArg (TangentialTrace.split t) h
    simp only [ChamberDegree.weakIncl_apply, incl_apply, TangentialTrace.split_mk, Prod.mk.injEq] at hh
    obtain ⟨hp, hn, hl, hx, hz, _⟩ := hh
    refine ⟨y.1.2.1, ?_⟩
    rw [dup_apply]
    exact Prod.ext
      (Prod.ext hn.symm (Prod.ext rfl hx.symm))
      (congrArg₂ Prod.mk hp (congrArg₂ Prod.mk hl hz))
  · rintro ⟨b,rfl⟩
    rw [diff_apply, dup_apply, ChamberDegree.weakIncl_apply, incl_apply]
    exact sub_self _

private theorem diff_row (u v : TangentialTrace) (ht : t.res = ∅) :
    diff t (transmissionRow t 1 (u,v)) = u - v := by
  rw [diff_apply, ChamberDegree.weakIncl_apply, incl_apply]
  apply TangentialTrace.ext_split t
  · simp only [map_sub, TangentialTrace.p_mk, transmissionRow, one_smul, sub_sub_sub_cancel_right,
      zero_sub, neg_sub]
  · simp only [map_sub, TangentialTrace.n_mk, transmissionRow, one_smul, sub_sub_sub_cancel_right, sub_zero]
  · simp only [map_sub, TangentialTrace.l_mk, transmissionRow, sub_sub_sub_cancel_right]
  · simp only [map_sub, TangentialTrace.axialProjection_mk, transmissionRow, one_pow, one_smul, sub_sub_sub_cancel_right, sub_zero]
  · simp only [map_sub, TangentialTrace.transverseProjection_mk, transmissionRow, one_smul, sub_sub_sub_cancel_right,
      zero_sub, neg_sub]
  · have := LowModes.subsingleton_spinorSpace ht
    exact Subsingleton.elim _ _

private theorem dup_row (u : TangentialTrace) :
    dup t (DegreeComparison.bRow t u) = transmissionRow t 1 (u,u) := by
  simp only [dup_apply, transmissionRow, one_smul, one_pow, sub_self, DegreeComparison.bRow]

private theorem dup_equiv (g : CentralizerGroup t.roots) (b : TangentialTrace.longitudinal t) :
    dup t ((TangentialTrace.longitudinalRep t).lin g b) = (transmissionCondition t).representation.lin g (dup t b) := by
  rw [dup_apply, dup_apply]
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact (map_zero ((TangentialTrace.negRep t).lin g)).symm
  · rfl
  · exact (map_zero ((LowModes.axialRepresentation t).lin g)).symm
  · exact (map_zero ((TangentialTrace.posRep t).lin g)).symm
  · rfl
  · exact (map_zero ((LowModes.transverseRepresentation t).lin g)).symm

public theorem transmission_rows {t : TorusAngles} (ht : t.res = ∅) :
    Cutting.Rows (DegreeComparison.bBoundaryTarget t) (transmissionCondition t) (DegreeComparison.bRow t) (transmissionRow t 1) :=
  ⟨dup t, diff t, dup_injective t, dup_equiv t, exact_at t, dup_row t,
    fun u v => diff_row t u v ht⟩

end Yamabe.TorusCap.Cigar

end

end OAI

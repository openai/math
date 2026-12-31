module

public import OAI.MeasureTheory.Langlands.HaarProb
public import OAI.NumberTheory.Langlands.HilbRepIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Averaging over compact groups

The definitions don't depend on the measurable space instance. They are
specified for compact topological groups.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

open MeasureTheory.Langlands

open _root_.MeasureTheory

variable {K : Type*} [Group K] [TopologicalSpace K] (π : HilbRep K)

open Classical in
/-- Integrated action with Haar probability. -/
def compactOp (f : K → ℂ) : π →L[ℂ] π :=
  if h : IsTopologicalGroup K ∧ CompactSpace K then
    have := h.1
    have := h.2
    letI : MeasurableSpace K := borel K
    have : BorelSpace K := ⟨rfl⟩
    π.op (haarProb K) f
  else 0

/-- Average, projector onto invariant vectors. -/
def avg : π →L[ℂ] π := π.compactOp (fun _ => 1)

variable [IsTopologicalGroup K] [CompactSpace K] [m : MeasurableSpace K] [BorelSpace K]

lemma compactOp_eq (f : K → ℂ) :
    π.compactOp f = π.op (haarProb K) f := by
  obtain rfl : m = borel K := BorelSpace.measurable_eq
  unfold compactOp
  rw [dite_eq_left ⟨inferInstance, inferInstance⟩]

lemma compactOp_apply {f : K → ℂ} (hf : Continuous f) (x : π) :
    π.compactOp f x = ∫ k, f k • π.ρ k x ∂haarProb K := by
  rw [compactOp_eq, op_apply]
  exact fun y => (hf.smul (π.continuous_ρ y)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma avg_apply (x : π) : π.avg x = ∫ k, π.ρ k x ∂haarProb K := by
  simp only [avg, compactOp_apply _ continuous_const, one_smul]

end OAI.NumberTheory.Langlands.HilbRep

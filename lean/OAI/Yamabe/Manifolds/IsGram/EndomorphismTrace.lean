module

public import OAI.Yamabe.Manifolds.Gram.Trace
public import Mathlib.LinearAlgebra.Trace

namespace OAI

/-! Gram trace and endomorphism trace. -/

@[expose] public section
noncomputable section
namespace Yamabe.Manifolds

open ContinuousLinearMap
variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {g : Gram E} {h : Gram F}
variable [FiniteDimensional ℝ E]

lemma IsGram.trace_smul (hg : IsGram g) (B : E →L[ℝ] E →L[ℝ] F)
    (ξ : E →L[ℝ] ℝ) (α : E →L[ℝ] F) (he : ∀ x, B x x = ξ x • α x) :
    g.trace B = α (g.inverse ξ) := by
  obtain ⟨b, hb⟩ := hg.exists_frame
  rw [hb.trace, hb.sharp, map_sum]
  simp only [he, map_smul]

lemma IsGram.trace_comp (hg : IsGram g) (L : E →L[ℝ] E) :
    g.trace (g ∘L L) = LinearMap.trace ℝ E L.toLinearMap := by
  let b := Module.finBasis ℝ E
  rw [Gram.trace_basis g b, LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, comp_apply, hg.symm, hg.apply_inverse]
  rfl

lemma IsGram.hom_trace (hg : IsGram g) (h : Gram F) (A B : E →L[ℝ] F) :
    g.hom h A B = LinearMap.trace ℝ E (g.adj h B ∘L A).toLinearMap := by
  rw [Gram.hom_apply, ← hg.trace_comp]
  exact hg.trace_congr fun x ↦ (hg.apply_adj h B (A x) x).symm

lemma IsGram.iso_adj [FiniteDimensional ℝ F] (hg : IsGram g) (hh : IsGram h) :
    IsGramIso (g.hom h) (h.hom g) (g.adj h) := by
  constructor
  · exact IsInvertible.of_inverse (g := h.adj g)
      (ContinuousLinearMap.ext (hh.adj_adj hg)) (ContinuousLinearMap.ext (hg.adj_adj hh))
  · intro A B
    rw [(hg.hom hh).symm A, hh.hom_trace, hg.hom_trace, hg.adj_adj hh]
    exact LinearMap.trace_comp_comm' (g.adj h A).toLinearMap B.toLinearMap

end Yamabe.Manifolds

end

end

end OAI

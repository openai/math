module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Tune.Scales.Extend
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Extending from a topologically generating subfield
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Tune

open Topology IntermediateField

universe u

variable {K L : Type u} [NormedField K] [NormedField L]

/-- Topological-algebraic generation by a subfield. -/
def Full (F : Subfield K) : Prop := Dense {x : K | IsAlgebraic F x}

variable {F E : Subfield K}

lemma Full.mono (h : Full F) (hle : F ≤ E) : Full E := by
  let := (Subfield.inclusion hle).toAlgebra
  have : IsScalarTower F E K := .of_algebraMap_eq fun _ => rfl
  exact Dense.mono (fun _ => IsAlgebraic.tower_top E) h

section

variable [IsUltrametricDist K] [IsUltrametricDist L]
  [CompleteSpace L] [IsAlgClosed L]
  {r : ℝ} (hr : 0 < r) {f : F →+* L} (h : Scales r f)
  (gen : Full F) (hn : ∃ x : F, 1 < ‖x‖)

include hr h gen hn

private lemma extend_of_complete [CompleteSpace F] :
    ∃ g : K →+* L, Scales r g ∧ ∀ x : F, g x = f x := by
  let A := algebraicClosure F K
  obtain ⟨f', h', e⟩ := h.extend_alg hr hn A (fun _ => rfl)
  have d : Dense (A : Set K) := Dense.mono (fun _ => mem_algebraicClosure_iff.mpr) gen
  obtain ⟨g, hg, t⟩ := h'.extend_dense hr A.val.toRingHom
    isometry_subtype_coe d.denseRange_val
  exact ⟨g, hg, fun x => (t _).trans (e x)⟩

lemma Scales.extend [CompleteSpace K] :
    ∃ g : K →+* L, Scales r g ∧ ∀ x : F, g x = f x := by
  let i := Subfield.inclusion F.le_topologicalClosure
  have := F.isClosed_topologicalClosure.completeSpace_coe
  have d : DenseRange i := by
    change DenseRange (Set.inclusion (show (F : Set K) ⊆ closure F from subset_closure))
    exact (denseRange_inclusion_iff _).mpr le_rfl
  obtain ⟨f', h', e⟩ := h.extend_dense hr i (fun _ _ => rfl) d
  obtain ⟨x, hx⟩ := hn
  obtain ⟨g, hg, t⟩ := extend_of_complete hr h' (gen.mono F.le_topologicalClosure) ⟨i x,hx⟩
  exact ⟨g, hg, fun y => (t (i y)).trans (e y)⟩

end

lemma Scales.surjective [IsAlgClosed K] [CompleteSpace K]
    {f : K →+* L} {r : ℝ} (h : Scales r f) (hr : 0 < r)
    (gen : Full f.fieldRange) : Function.Surjective f := by
  have := IsAlgClosed.of_ringEquiv _ _ f.rangeRestrictFieldEquiv
  intro y
  refine closure_minimal ?_ (h.inducing hr).isComplete_range.isClosed (gen y)
  intro x hx
  have a : x ∈ algebraicClosure f.fieldRange L := mem_algebraicClosure_iff.mpr hx
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure f.fieldRange L)] at a
  obtain ⟨z,rfl⟩ := a
  exact z.property

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Tune

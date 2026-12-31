module

public import OAI.NumberTheory.Langlands.BasicTop
public import OAI.NumberTheory.Langlands.MGL.LastRow
public import OAI.LieTheory.Langlands.OpenUnits

/-!
# Last row, topologically
-/

public section

namespace OAI.NumberTheory.Langlands.MGL

open Topology

variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [IsOpenUnits R]
variable {n : ℕ}

lemma isOpenMap_lastRow : IsOpenMap (lastRow (n := n) (R := R)) := by
  cases n with
  | zero => exact fun _ _ => isOpen_discrete _
  | succ n =>
    have ho : IsOpenMap (fun A : Matrix (Fin (n+1)) (Fin (n+1)) R => A (Fin.last n)) :=
      isOpenMap_eval _
    have eq : lastRow (n := n+1) (R := R) = _ :=
      funext fun g => funext fun j => lastRow_apply g j
    rw [eq]
    exact ho.comp IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap

lemma exists_local_section_lastRow (g : MGL n R) :
    ∃ S, IsOpen S ∧ lastRow g ∈ S ∧
      ∃ f, f (lastRow g) = g ∧ ContinuousOn f S ∧ ∀ x ∈ S, lastRow (f x) = x := by
  cases n with
  | zero =>
    exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun _ => g, rfl, continuousOn_const,
      fun _ _ => Subsingleton.elim ..⟩
  | succ n =>
    classical
    let A := g.val.updateRow (Fin.last n)
    have hc : Continuous A :=
      Continuous.matrix_updateRow _ continuous_const continuous_id
    have he : A (lastRow g) = g.val := by
      rw [show lastRow g = _ from funext (lastRow_apply g)]
      exact Matrix.updateRow_eq_self ..
    let S := A ⁻¹' Set.range Units.val
    have hg : lastRow g ∈ S := ⟨g, he.symm⟩
    let f (x : Fin (n+1) → R) := Function.invFun Units.val (A x)
    have hf : Set.EqOn (Units.val ∘ f) A S := fun _ hx => Function.invFun_eq hx
    refine ⟨S, IsOpenUnits.isOpenEmbedding_unitsVal.isOpen_range.preimage hc, hg, f,
      Units.ext ((hf hg).trans he), ?_, fun x hx => ?_⟩
    · exact IsOpenUnits.isOpenEmbedding_unitsVal.isEmbedding.continuousOn_iff.mpr
        (hc.continuousOn.congr hf)
    · ext
      rw [lastRow_apply, show (f x).val = _ from hf hx]
      simp [A]

end OAI.NumberTheory.Langlands.MGL

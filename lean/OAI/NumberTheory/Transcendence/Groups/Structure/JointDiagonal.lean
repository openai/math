module

public import OAI.NumberTheory.Transcendence.Groups.Structure.SSDiagonal
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-!
# Simultaneous diagonalization
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n] [IsAlgClosed K]

/-- Simultaneous diagonalization of commuting semisimples -/
theorem exists_simultaneous_diagonal {ι : Type*} (A : ι → Matrix n n K)
    (hs : ∀ i, IsSS (A i)) (hc : ∀ i j, Commute (A i) (A j)) :
    ∃ B : GL n K, ∀ i, ∃ d, A i * B.val = B.val * diagonal d := by
  -- As in SSDiagonal, JordanGroup
  let f (i) : Module.End K (n → K) := Matrix.toLinAlgEquiv' (A i)
  let S := {v : n → K | ∀ i, ∃ d, A i *ᵥ v = (d : K) • v}
  have span : ⊤ ≤ Submodule.span K S := by
    rw [← Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute f
      (fun i j _ => (hc i j).map Matrix.toLinAlgEquiv')
      (fun _ => Module.End.iSup_maxGenEigenspace_eq_top _)]
    refine iSup_le fun d v hv => Submodule.subset_span fun i => ⟨d i, ?_⟩
    have hh := iInf_le (fun j => (f j).maxGenEigenspace (d j)) i hv
    have h : (f i).IsSemisimple := hs i
    rw [h.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] at hh
    exact Module.End.mem_eigenspace_iff.mp hh
  let e := Pi.basisFun K n
  let b' := Module.Basis.ofSpan span
  let b := b'.reindex (b'.indexEquiv e)
  let B : GL n K :=
    ⟨e.toMatrix b, b.toMatrix e,
     by rw [Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_self],
     by rw [Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_self]⟩
  refine ⟨B, fun i => ?_⟩
  have mem (k) : b k ∈ S :=
    Module.Basis.ofSpan_subset span (by unfold b; rw [Module.Basis.reindex_apply]; exact ⟨_, rfl⟩)
  choose d hd using (fun k => mem k i)
  have entry (j k : n) : B.val j k = b k j := Pi.basisFun_repr ..
  refine ⟨d, Matrix.ext fun j k => ?_⟩
  rw [mul_diagonal, entry, mul_comm, mul_apply]
  simp only [entry]
  exact congrFun (hd k) j

end OAI.NumberTheory.Transcendence.Groups

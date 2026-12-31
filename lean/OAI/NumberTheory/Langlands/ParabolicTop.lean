module

public import OAI.NumberTheory.Langlands.BasicTop
public import OAI.NumberTheory.Langlands.Parabolic

/-!
# Topology of parabolic groups
-/

public section

open Topology

namespace OAI.NumberTheory.Langlands

variable {n : ℕ}

namespace Blocks

variable {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
variable {R : Type} [TopologicalSpace R]

@[fun_prop]
lemma continuous_slice (i j : ι) :
    Continuous fun A : Matrix (Fin n) (Fin n) R => s.slice A i j :=
  continuous_matrix fun _ _ => continuous_id.matrix_elem _ _

lemma continuous_of_slice {X : Type*} [TopologicalSpace X]
    {f : X → Matrix (Fin n) (Fin n) R}
    (h : ∀ i j, Continuous fun x => s.slice (f x) i j) :
    Continuous f := by
  refine continuous_matrix fun a b => ?_
  obtain ⟨i,y,rfl⟩ := s.exists_coord a
  obtain ⟨j,z,rfl⟩ := s.exists_coord b
  exact (h i j).matrix_elem y z

@[fun_prop]
lemma continuous_ofSlices : Continuous (s.ofSlices (R := R)) := by
  refine s.continuous_of_slice fun i j => ?_
  simp_rw [slice_ofSlices]
  exact (continuous_apply j).comp (continuous_apply i)

variable [CommRing R]

@[fun_prop]
lemma continuous_blockDiagonal : Continuous (s.blockDiagonal (R := R)) := by
  refine s.continuous_of_slice fun i j => ?_
  by_cases h : i = j
  · subst j
    simp_rw [slice_blockDiagonal]
    exact continuous_apply i
  · simp_rw [s.slice_blockDiagonal_of_ne _ h]
    exact continuous_const

section Closed

variable [T2Space R]

lemma isClosed_parabolic : IsClosed (s.parabolic R : Set (MGL n R)) := by
  have : (s.parabolic R : Set (MGL n R)) =
      ⋂ i, ⋂ j, ⋂ (_ : s.idx j < s.idx i), {g | g.val i j = 0} := by
    ext g
    simp [mem_parabolic]
  rw [this]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (MGL.continuous_entry i j) continuous_const

lemma isClosed_unipotent : IsClosed (s.unipotent R : Set (MGL n R)) := by
  have : (s.unipotent R : Set (MGL n R)) =
      ⋂ i, ⋂ j, ⋂ (_ : s.idx j ≤ s.idx i),
        {g | g.val i j = (1 : Matrix (Fin n) (Fin n) R) i j} := by
    ext g
    simp [mem_unipotent]
  rw [this]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (MGL.continuous_entry i j) continuous_const

lemma isClosed_lower : IsClosed (s.lower R : Set (MGL n R)) := by
  have : (s.lower R : Set (MGL n R)) = MGL.transpose ⁻¹' (s.parabolic R : Set (MGL n R)) :=
    Set.ext fun _ => s.mem_lower_iff_transpose
  rw [this]
  exact s.isClosed_parabolic.preimage MGL.continuous_transpose

lemma isClosed_lowerUnipotent : IsClosed (s.lowerUnipotent R : Set (MGL n R)) := by
  have : (s.lowerUnipotent R : Set (MGL n R)) =
      MGL.transpose ⁻¹' (s.unipotent R : Set (MGL n R)) :=
    Set.ext fun _ => s.mem_lowerUnipotent_iff_transpose
  rw [this]
  exact s.isClosed_unipotent.preimage MGL.continuous_transpose

variable [LocallyCompactSpace (MGL n R)]

instance : LocallyCompactSpace (s.parabolic R) := s.isClosed_parabolic.locallyCompactSpace
instance : LocallyCompactSpace (s.unipotent R) := s.isClosed_unipotent.locallyCompactSpace
instance : LocallyCompactSpace (s.lower R) := s.isClosed_lower.locallyCompactSpace
instance : LocallyCompactSpace (s.lowerUnipotent R) :=
  s.isClosed_lowerUnipotent.locallyCompactSpace

end Closed

variable [IsTopologicalRing R]

@[fun_prop]
lemma continuous_block : Continuous (s.block (R := R)) :=
  continuous_unitsHom
    (s.continuous_blockDiagonal.comp
      (continuous_pi fun i => Units.continuous_val.comp (continuous_apply i)))

@[fun_prop]
lemma continuous_blockP : Continuous (s.blockP (R := R)) :=
  s.continuous_block.subtype_mk _

@[fun_prop]
lemma continuous_proj : Continuous (s.proj (R := R)) := by
  refine continuous_pi fun i => ?_
  exact continuous_unitsHom (f := (Pi.evalMonoidHom _ i).comp s.proj)
    ((s.continuous_slice i i).comp (Units.continuous_val.comp continuous_subtype_val))

@[fun_prop]
lemma continuous_lowerProj : Continuous (s.lowerProj (R := R)) := by
  refine continuous_pi fun i => ?_
  exact continuous_unitsHom (f := (Pi.evalMonoidHom _ i).comp s.lowerProj)
    ((s.continuous_slice i i).comp (Units.continuous_val.comp continuous_subtype_val))

lemma isClosedEmbedding_blockP [T2Space R] :
    IsClosedEmbedding (s.blockP (R := R)) :=
  Function.LeftInverse.isClosedEmbedding s.proj_blockP s.continuous_proj s.continuous_blockP

lemma isClosedEmbedding_block [T2Space R] : IsClosedEmbedding (s.block (R := R)) :=
  s.isClosed_parabolic.isClosedEmbedding_subtypeVal.comp s.isClosedEmbedding_blockP

@[fun_prop]
lemma continuous_lowerEquiv : Continuous (s.lowerEquiv (R := R)) :=
  (MGL.continuous_contragredient.comp continuous_subtype_val).subtype_mk _

@[fun_prop]
lemma continuous_lowerEquiv_symm : Continuous (s.lowerEquiv (R := R)).symm :=
  (MGL.continuous_contragredient.comp continuous_subtype_val).subtype_mk _

end Blocks

namespace MGL

variable {R : Type} [TopologicalSpace R] [CommRing R]

lemma isClosed_borel [T2Space R] : IsClosed (borel n R : Set (MGL n R)) :=
  (Blocks.ones n).isClosed_parabolic

lemma isClosed_unip [T2Space R] : IsClosed (unip n R : Set (MGL n R)) :=
  (Blocks.ones n).isClosed_unipotent

variable [IsTopologicalRing R]

@[fun_prop]
lemma continuous_simpleSum : Continuous (simpleSum (n := n) (R := R)) := by
  unfold simpleSum
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  split
  · exact continuous_entry i j
  · exact continuous_const

@[fun_prop]
lemma continuous_superdiag : Continuous (superdiag (n := n) (R := R)) :=
  (continuous_simpleSum (R := R)).comp continuous_subtype_val

@[fun_prop]
lemma continuous_diagProj : Continuous (diagProj (n := n) (R := R)) :=
  continuous_pi fun i => Matrix.GeneralLinearGroup.continuous_det.comp
    ((continuous_apply i).comp (Blocks.ones n).continuous_proj)

lemma isClosedEmbedding_diag [T2Space R] : IsClosedEmbedding (diag (n := n) (R := R)) :=
  let e (a : Fin n → Rˣ) : borel n R := ⟨diag a, diag_mem_borel a⟩
  have he : IsClosedEmbedding e :=
    Function.LeftInverse.isClosedEmbedding diagProj_diag continuous_diagProj
      (continuous_diag.subtype_mk _)
  isClosed_borel.isClosedEmbedding_subtypeVal.comp he

end MGL

end OAI.NumberTheory.Langlands

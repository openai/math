module

public import OAI.NumberTheory.Langlands.MGL.Binary
public import OAI.NumberTheory.Langlands.ParabolicTop

/-!
# Topology of two-block embeddings
-/

@[expose] public section

noncomputable section

open Topology

namespace OAI.NumberTheory.Langlands.MGL

variable {a b m n : ℕ} {R : Type} [CommRing R] [TopologicalSpace R]

section Two

variable (h : a + b = n)

@[fun_prop]
lemma continuous_pairEquiv : Continuous (pairEquiv a b h (R := R)) := by
  refine continuous_pi fun i => ?_
  cases i
  · exact continuous_fst
  · exact continuous_snd

@[fun_prop]
lemma continuous_pairEquiv_symm : Continuous (pairEquiv a b h (R := R)).symm :=
  (continuous_apply false).prodMk (continuous_apply true)

@[fun_prop]
lemma continuous_radMat : Continuous (radMat h (R := R)) := by
  apply (Blocks.bin a b h).continuous_of_slice
  rintro (_|_) (_|_) <;> simp [radMat, continuous_const, continuous_id']

variable [IsTopologicalRing R]

@[fun_prop]
lemma continuous_block₂ : Continuous (block₂ a b h (R := R)) :=
  (Blocks.bin a b h).continuous_block.comp (continuous_pairEquiv h)

lemma isClosedEmbedding_block₂ [T2Space R] :
    IsClosedEmbedding (block₂ a b h (R := R)) :=
  (Blocks.bin a b h).isClosedEmbedding_block.comp
    (Function.LeftInverse.isClosedEmbedding (pairEquiv a b h).symm_apply_apply
      (continuous_pairEquiv_symm h) (continuous_pairEquiv h))

@[fun_prop]
lemma continuous_proj₂ : Continuous (proj₂ a b h (R := R)) :=
  (continuous_pairEquiv_symm h).comp (Blocks.bin a b h).continuous_proj

@[fun_prop]
lemma continuous_rad₂ : Continuous (rad₂ a b h (R := R)) :=
  Units.continuous_iff.mpr ⟨continuous_radMat h, (continuous_radMat h).comp continuous_neg⟩

lemma isClosedEmbedding_rad₂ [T2Space R] :
    IsClosedEmbedding (rad₂ a b h (R := R)) :=
  Function.LeftInverse.isClosedEmbedding (fun X => slice_rad₂_ur h X)
    (((Blocks.bin a b h).continuous_slice false true).comp Units.continuous_val)
    (continuous_rad₂ h)

@[fun_prop]
lemma continuous_radEquiv : Continuous (radEquiv a b h (R := R)) :=
  (continuous_rad₂ h).subtype_mk _

omit [IsTopologicalRing R] in
@[fun_prop]
lemma continuous_radEquiv_symm : Continuous (radEquiv a b h (R := R)).symm :=
  ((Blocks.bin a b h).continuous_slice false true).comp
    (Units.continuous_val.comp continuous_subtype_val)

end Two

@[fun_prop]
lemma continuous_lastCol : Continuous (lastCol (R := R) (n := n)) :=
  continuous_pi fun _ => continuous_entry _ _

variable [IsTopologicalRing R]

@[fun_prop]
lemma continuous_embedUL (h : m ≤ n) : Continuous (embedUL h (R := R)) :=
  (continuous_block₂ (Nat.add_sub_of_le h)).comp (continuous_id.prodMk continuous_const)

lemma isClosedEmbedding_embedUL [T2Space R] (h : m ≤ n) :
    IsClosedEmbedding (embedUL h (R := R)) :=
  (isClosedEmbedding_block₂ (Nat.add_sub_of_le h)).comp
    (Function.LeftInverse.isClosedEmbedding (fun _ => rfl) continuous_fst
      (continuous_id.prodMk continuous_const))

@[fun_prop]
lemma continuous_column : Continuous (column (R := R) (n := n)) :=
  (continuous_rad₂ rfl).comp
    (continuous_matrix fun i _ => continuous_apply i)

lemma isClosedEmbedding_column [T2Space R] :
    IsClosedEmbedding (column (R := R) (n := n)) :=
  Function.LeftInverse.isClosedEmbedding lastCol_column continuous_lastCol continuous_column

@[fun_prop]
lemma continuous_mirabProj : Continuous (mirabProj (R := R) (n := n)) :=
  (continuous_proj₂ rfl).fst.comp (continuous_subtype_val.subtype_mk _)

@[fun_prop]
lemma continuous_mirabLift : Continuous (mirabLift (R := R) (n := n)) :=
  (continuous_embedUL _).subtype_mk _

@[fun_prop]
lemma continuous_mirabColumn : Continuous (mirabColumn (R := R) (n := n)) :=
  (continuous_column (R := R)).subtype_mk _

@[fun_prop]
lemma continuous_mirabEquiv : Continuous (mirabEquiv (R := R) (n := n)) :=
  (continuous_lastCol.comp continuous_subtype_val).prodMk continuous_mirabProj

@[fun_prop]
lemma continuous_mirabEquiv_symm : Continuous (mirabEquiv (R := R) (n := n)).symm :=
  (continuous_mirabColumn.comp continuous_fst).mul (continuous_mirabLift.comp continuous_snd)

/-- Mirabolic coordinates as a homeomorphism. -/
def mirabHomeomorph : mirab (n+1) R ≃ₜ (Fin n → R) × MGL n R where
  toEquiv := mirabEquiv
  continuous_toFun := continuous_mirabEquiv
  continuous_invFun := continuous_mirabEquiv_symm

end OAI.NumberTheory.Langlands.MGL

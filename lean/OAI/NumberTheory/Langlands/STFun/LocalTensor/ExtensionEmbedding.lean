module

public import OAI.NumberTheory.Langlands.FBLMSSample
import OAI.NumberTheory.Langlands.EvalRestriction

/-!
# Local extension embedding

Like sampling, but for an extension preserving ordinary lengths.
Row preservation uses restriction of evaluations.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.STFun.LocalTensor

open CategoryTheory.Langlands

open scoped Ac
open FB BF

universe u

variable {C D : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [Abel D] [TauDepth D] [Measured D] [LocalCore D]
  [SemTensor D] [TailTensor D]
  {F : STFun C D} (h : F.LocalTensor)
  (k : ∀ X, len D (F X) = len C X)

include k in
theorem evlen_row (e : Eval D) (A : Row (FB C)) :
    evlen e (win 1 (h.fb A.obj)) = A.dim := by
  obtain ⟨e',eq⟩ := h.restrict_eval k e
  exact (eq _).trans (A.eval_dim e')

@[instance_reducible] def extensionRows :
    RowFun (FB C) (FB D) where
  toTFun := h.fbT
  grade := 1
  active A := ⟨_, A.dim_pos, fun e => h.evlen_row k e A⟩
  dim _ := k _

variable [LMS.CompletionTheory.{u}]

/-- The action on bounded lattices induces an embedding of systems. -/
theorem extensionEmbedding :
    ∃ i : (system C).Embedding ((system D).pull (h.extensionRows k)),
      ∀ {A : Row (FB C)} (x : BL A.obj),
        i (A.point x) = ((h.extensionRows k).row A).point (h.bl x) := by
  let f : (raw C).Hom ((raw D).pull (h.extensionRows k)) := {
    toFun x := ⟨h.bl x.val⟩
    map_zero _ := Weight.ext (h.bl_base _)
    map_shift _ _ := Weight.ext (h.bl_move _ _)
    map_act i _ := Weight.ext (h.bl_act_bd i.toIsoA _)
    map_sum _ _ _ := Weight.ext (h.bl_sum_bd _ _)
    map_mul _ _ := Weight.ext (h.bl_tensor _ _)
    map_sup _ _ := Weight.ext (h.bl_sup _ _)
    map_inf _ _ := Weight.ext (h.bl_inf _ _) }
  let g := f.trans (((rawEmb D).pull _).toHom)
  have eq (A) (x y : raw C A) :
      gap (rawEmb C x) (rawEmb C y) = gap (g x) (g y) := by
    have he : (len D).precomp h.exact = len C := by ext; exact k _
    let B := (h.extensionRows k).row A
    change gap (A.point x.val) (A.point y.val) =
      gap (B.point (h.bl x.val)) (B.point (h.bl y.val))
    rw [Row.gap_point, Row.gap_point, RowFun.row_dim, BL.gap_eq_bGap, BL.gap_eq_bGap,
      h.toLocalExact.bGap_bl, he]
  obtain ⟨i, hi⟩ := LMS.Hom.exists_embedding_of_dense
    (rawEmb C).toHom g (completion C).dense (eq _)
  exact ⟨i, fun x => hi ⟨x⟩⟩

end OAI.NumberTheory.Langlands.STFun.LocalTensor

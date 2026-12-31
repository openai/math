module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
public import OAI.NumberTheory.Langlands.ActionA.ModuleRestrict
import OAI.NumberTheory.Langlands.ActionA.RestrictCoherent
import OAI.NumberTheory.Langlands.ShortExactA.Three
import OAI.NumberTheory.Langlands.AbelOp
import OAI.NumberTheory.Langlands.OpExact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion

/-!
# Neutral action on coherent objects
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace BiAF

variable {A B C : Ac} [Abel A] [Abel B] [Abel C]

open ShortExactA in
/-- Exactness in `BiAF.left` descends to cokernels if right argument acts by exact functors.
Here left/right refer to `BiAF.left` and `BiAF.right` respectively. -/
theorem exact_left_cokernel (F : BiAF A B C) (hr : ∀ Y, (F.right Y).Exact)
    {X X' X'' : A} {f : Mor X X'} {g : Mor X' X''} (h : ShortExactA f g)
    (hX : (F.left X).Exact) (hX' : (F.left X').Exact) :
    (F.left X'').Exact := by
  intro Y Y' Y'' i p k
  refine op_iff.mp (ShortExactA.three_by_three_top
    (op_iff.mpr (hr Y'' h)) (op_iff.mpr (hr Y' h)) (op_iff.mpr (hr Y h))
    (op_iff.mpr (hX' k)) (op_iff.mpr (hX k)) ?_ ?_ ?_ ?_)
  · exact congrArg Mor.op ((F.leftAT g).natural p).symm
  · exact congrArg Mor.op ((F.leftAT g).natural i).symm
  · exact congrArg Mor.op ((F.leftAT f).natural p).symm
  · exact congrArg Mor.op ((F.leftAT f).natural i).symm

end BiAF

namespace ArithmeticIntersections.Arith

variable (R : Arith) [NeutralTensor R]

/-- Tensoring on the right by neutral coefficients. -/
@[instance_reducible] def nAction : ActionA R.C R.N :=
  (ActionA.regular R.C).restrict R.nObjT

theorem coherent_nAction : R.nAction.Coherent :=
  (ActionA.regular_coherent _).restrict _

theorem exact_nAction_right (a : R.N) : (R.nAction.right a).Exact :=
  R.exact_right (R.nObj a)

theorem exact_nAction_left (X : R.C) : (R.nAction.left X).Exact := by
  have h (Y : R.C) [IsBundle Y] : (R.nAction.left Y).Exact :=
    R.exact_nObj.seq (R.exact_left Y)
  obtain ⟨Y, p, hY, hp⟩ := R.cover' X
  have : IsBundle Y := ⟨hY⟩
  exact R.nAction.exact_left_cokernel R.exact_nAction_right
    ⟨p.ker.incl_monic, p.exact_ker, hp⟩ (h _) (h _)

end ArithmeticIntersections.Arith
end OAI.NumberTheory.Langlands

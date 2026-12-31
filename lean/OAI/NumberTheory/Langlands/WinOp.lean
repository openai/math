module

public import OAI.NumberTheory.Langlands.TensorSbBasic

public import OAI.NumberTheory.Langlands.LocalOp
public import OAI.NumberTheory.Langlands.FB.FBTensor

/-!
# Window evaluation into the prefix tensor
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands
open scoped Ac WindowOp

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]

namespace FB

/-- Window evaluation is also monoidal in the prefix orientation.
`open scoped OAI.NumberTheory.Langlands.WindowOp` for the corresponding tensor on `C.op`. -/
@[instance_reducible] def winOp (d : ℝ) : STFun (FB C).op C.op where
  toAF := (win d).op
  mul X Y := (isIso_winComp_win X.unop (killed_win d Y.unop)).iso.op
  mul_nat {X X' Y Y'} f g := congrArg Mor.op
    (winComp_nat (killed_win d X'.unop) (killed_win d Y'.unop)
      (killed_win d X.unop) (killed_win d Y.unop)
      ((win d).map f.unop) ((win d).map g.unop))
  assoc X Y Z := congrArg Mor.op (winComp_assoc_inv
    (killed_win d X.unop) (killed_win d Y.unop) (killed_win d Z.unop))
  braid X Y := congrArg Mor.op
    (winComp_braid_inv (killed_win d X.unop) (killed_win d Y.unop))

theorem winOp_mul_unop (d : ℝ) (X Y : (FB C).op) :
    ((winOp d).mul X Y).hom.unop = winComp d _ _ := rfl

end FB

open Depths

variable [Abel C.op] {X Y : C} {d : ℝ}

theorem winComp_pull_tensor_top (hx : Killed d X) (S : Sb X) (B : FB C) :
    (winComp d X (win d B)).pull
      (S.op.tensor (⊤ : Sb (win d B).op)).unop =
    S.tensor ⊤ := by
  rw [Sb.tensor_top, S.op_eq_range, AF.sub_range_of_monic _ (S.proj.monic_op.mpr S.proj_epic),
    Sb.unop_range, Sb.tensor_top, (tRight_rightExact _).sub_eq_ker_proj]
  change _ = (S.proj ▷ₐ win d B).ker
  have hy := killed_win d B
  have hq := hx.epic S.proj_epic
  change (winComp d X _).pull (S.proj ▷ₛ win d B).ker = _
  rw [← Mor.ker_seq, winComp_nat hx hy hq hy,
    (isIso_winComp_win_right hq B).monic.ker_seq]

theorem winComp_pull_top_tensor (A : FB C) (hy : Killed d Y) (S : Sb Y) :
    (winComp d (win d A) Y).pull
      ((⊤ : Sb (win d A).op).tensor S.op).unop =
    (⊤ : Sb (win d A)).tensor S := by
  rw [Sb.top_tensor, S.op_eq_range, AF.sub_range_of_monic _ (S.proj.monic_op.mpr S.proj_epic),
    Sb.unop_range, Sb.top_tensor, (tLeft_rightExact _).sub_eq_ker_proj]
  have hx := killed_win d A
  have hq := hy.epic S.proj_epic
  change (winComp d _ Y).pull (win d A ◁ₛ S.proj).ker = (win d A ◁ₐ S.proj).ker
  rw [← Mor.ker_seq, winComp_nat hx hy hx hq, (isIso_winComp_win A hq).monic.ker_seq]

end OAI.NumberTheory.Langlands

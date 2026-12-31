module

public import OAI.NumberTheory.Langlands.OpSb
public import OAI.NumberTheory.Langlands.AbelLength
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Opposite length
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {C : Ac} [Abel C] [Abel C.op] {G : Type*} [AddCommMonoid G] [PartialOrder G]
  {X Y : C}

namespace Length

variable (ℓ : Length C G)

def op : Length C.op G where
  toFun U := ℓ U.unop
  zero := ℓ.zero
  add h := (ℓ.add (ShortExactA.unop_iff.mpr h)).trans (add_comm _ _)
  nonneg _ := ℓ.nonneg _

@[simp] theorem op_apply (U : C.op) : ℓ.op U = ℓ U.unop := rfl

theorem Faithful.op {ℓ : Length C G} (h : ℓ.Faithful) : ℓ.op.Faithful := fun U => h U.unop

theorem sb_op_eq (S : Sb X) : ℓ.op.sb S.op = ℓ S.quot :=
  (ℓ.op.iso S.opObjIso).symm

theorem sb_add_sb_op (S : Sb X) : ℓ.sb S + ℓ.op.sb S.op = ℓ X := by
  rw [sb_op_eq, sb_add_quot]

@[simp] theorem rk_op (f : Mor X Y) : ℓ.op.rk f.op = ℓ.rk f := by
  rw [rk, ← Sb.op_ker, sb_op_eq, ← rk_eq_quot_ker]

variable (ℓ : Length C ℝ)

@[simp] theorem sb_op (S : Sb X) : ℓ.op.sb S.op = ℓ X - ℓ.sb S :=
  eq_sub_of_add_eq' (ℓ.sb_add_sb_op S)

@[simp] theorem sbDist_op (S T : Sb X) : ℓ.op.sbDist S.op T.op = ℓ.sbDist S T := by
  rw [sbDist, ← Sb.op_inf, ← Sb.op_sup, sb_op, sb_op, sub_sub_sub_cancel_left]
  rfl

theorem Complete.op {ℓ : Length C ℝ} (h : ℓ.Complete) : ℓ.op.Complete := by
  intro U s hs
  obtain ⟨S, hS⟩ := h U.unop (fun i => (s i).unop) (by
    simpa only [← ℓ.sbDist_op, Sb.op_unop])
  exact ⟨S.op, by simp only [← ℓ.sbDist_op, Sb.op_unop] at hS; exact hS⟩

end Length

variable [Measured C]

instance : Measured C.op := ⟨(len C).op, (len_faithful C).op⟩

theorem len_op : len C.op = (len C).op := rfl

@[simp] theorem len_apply_op (X : C) : len C.op X.op = len C X := rfl

@[simp] theorem len_sb_op (S : Sb X) : (len C.op).sb S.op = len C X - (len C).sb S :=
  (len C).sb_op S

@[simp] theorem len_rk_op (f : Mor X Y) : (len C.op).rk f.op = (len C).rk f :=
  (len C).rk_op f

instance [LengthComplete C] : LengthComplete C.op := ⟨LengthComplete.complete.op⟩

end OAI.NumberTheory.Langlands

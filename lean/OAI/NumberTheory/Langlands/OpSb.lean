module

public import OAI.NumberTheory.Langlands.OpExact
public import OAI.NumberTheory.Langlands.AFBasic

/-!
# Duality for subobjects

`S.op` and `T.unop` are inverse order anti-isomorphisms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] [Abel C.op]
variable {X Y : C} {U V : C.op}

namespace Sb

def op (S : Sb X) : Sb X.op := S.incl.op.ker

def unop (T : Sb U) : Sb U.unop := T.incl.unop.ker

theorem op_eq_range (S : Sb X) : S.op = S.proj.op.range :=
  (ExactA.op_iff.mpr S.short.exact).range.symm

@[simp] theorem op_ker (f : Mor X Y) : f.ker.op = f.op.range :=
  (ExactA.op_iff.mpr f.exact_ker).range.symm

@[simp] theorem op_range (f : Mor X Y) : f.range.op = f.op.ker :=
  f.range.op_eq_range.trans (ExactA.op_iff.mpr f.exact_range).range

@[simp] theorem op_le_op {S T : Sb X} : S.op ≤ T.op ↔ T ≤ S := by
  rw [S.op_eq_range, op, Mor.range_le_ker_iff]
  change T.incl ≫ₐ S.proj = 0 ↔ T ≤ S
  rw [← Mor.range_le_ker_iff, range_incl, ker_proj]

theorem unop_eq_range (S : Sb U) : S.unop = S.proj.unop.range :=
  (ExactA.unop_iff.mpr S.short.exact).range.symm

@[simp] theorem unop_ker (f : Mor U V) : f.ker.unop = f.unop.range :=
  (ExactA.unop_iff.mpr f.exact_ker).range.symm

@[simp] theorem unop_range (f : Mor U V) : f.range.unop = f.unop.ker :=
  f.range.unop_eq_range.trans (ExactA.unop_iff.mpr f.exact_range).range

@[simp] theorem unop_le_unop {S T : Sb U} : S.unop ≤ T.unop ↔ T ≤ S := by
  rw [S.unop_eq_range, unop, Mor.range_le_ker_iff]
  change T.incl ≫ₐ S.proj = 0 ↔ T ≤ S
  rw [← Mor.range_le_ker_iff, range_incl, ker_proj]

@[simp] theorem unop_op (S : Sb X) : S.op.unop = S :=
  (unop_ker S.incl.op).trans S.range_incl

@[simp] theorem op_unop (T : Sb U) : T.unop.op = T :=
  (op_ker T.incl.unop).trans T.range_incl

def opOrderIso (X : C) : Sb X ≃o (Sb X.op)ᵒᵈ where
  toFun S := S.op
  invFun T := unop T
  left_inv := unop_op
  right_inv T := op_unop T
  map_rel_iff' := op_le_op

def unopOrderIso (U : C.op) : Sb U ≃o (Sb U.unop)ᵒᵈ where
  toFun S := S.unop
  invFun T := op T
  left_inv := op_unop
  right_inv T := unop_op T
  map_rel_iff' := unop_le_unop

@[simp] theorem op_inj {S T : Sb X} : S.op = T.op ↔ S = T :=
  (opOrderIso X).injective.eq_iff

@[simp] theorem op_sup (S T : Sb X) : (S ⊔ T).op = S.op ⊓ T.op :=
  (opOrderIso X).map_sup S T

@[simp] theorem op_inf (S T : Sb X) : (S ⊓ T).op = S.op ⊔ T.op :=
  (opOrderIso X).map_inf S T

@[simp] theorem op_bot (X : C) : (⊥ : Sb X).op = ⊤ := (opOrderIso X).map_bot

@[simp] theorem op_top (X : C) : (⊤ : Sb X).op = ⊥ := (opOrderIso X).map_top

@[simp] theorem unop_inj {S T : Sb U} : S.unop = T.unop ↔ S = T :=
  (unopOrderIso U).injective.eq_iff

@[simp] theorem unop_sup (S T : Sb U) : (S ⊔ T).unop = S.unop ⊓ T.unop :=
  (unopOrderIso U).map_sup S T

@[simp] theorem unop_inf (S T : Sb U) : (S ⊓ T).unop = S.unop ⊔ T.unop :=
  (unopOrderIso U).map_inf S T

@[simp] theorem unop_bot (U : C.op) : (⊥ : Sb U).unop = ⊤ := (unopOrderIso U).map_bot

@[simp] theorem unop_top (U : C.op) : (⊤ : Sb U).unop = ⊥ := (unopOrderIso U).map_top

@[simp] theorem op_push (f : Mor X Y) (S : Sb X) :
    (f.push S).op = f.op.pull S.op := by
  calc
    _ = (S.incl ≫ₐ f).range.op := by rw [Mor.range_seq, range_incl]
    _ = _ := by rw [op_range, Mor.op_seq, Mor.ker_seq]; rfl

@[simp] theorem op_pull (f : Mor X Y) (T : Sb Y) :
    (f.pull T).op = f.op.push T.op := by
  calc
    _ = (f ≫ₐ T.proj).ker.op := by rw [Mor.ker_seq, ker_proj]
    _ = _ := by rw [op_ker, Mor.op_seq, Mor.range_seq, T.op_eq_range]

/-- A dual of the quotient is the opposite subobject. -/
def opObjIso (S : Sb X) : IsoA S.quot.op S.op.obj :=
  (S.proj.monic_op.mpr S.proj_epic).iso S.op.incl_monic
    (by rw [range_incl]; exact S.op_eq_range.symm)

@[simp] theorem opObjIso_incl (S : Sb X) :
    S.opObjIso.hom ≫ₐ S.op.incl = S.proj.op := Mor.Monic.iso_hom ..

def opQuotIso (S : Sb X) : IsoA S.obj.op S.op.quot :=
  (S.incl.epic_op.mpr S.incl_monic).iso S.op.proj_epic
    (by rw [ker_proj]; rfl)

@[simp] theorem incl_opQuotIso (S : Sb X) :
    S.incl.op ≫ₐ S.opQuotIso.hom = S.op.proj := Mor.Epic.iso_hom ..

@[simp] theorem unop_push (f : Mor U V) (S : Sb U) :
    (f.push S).unop = f.unop.pull S.unop := by
  calc
    _ = (S.incl ≫ₐ f).range.unop := by rw [Mor.range_seq, range_incl]
    _ = _ := by rw [unop_range, Mor.unop_seq, Mor.ker_seq]; rfl

@[simp] theorem unop_pull (f : Mor U V) (T : Sb V) :
    (f.pull T).unop = f.unop.push T.unop := by
  calc
    _ = (f ≫ₐ T.proj).ker.unop := by rw [Mor.ker_seq, ker_proj]
    _ = _ := by rw [unop_ker, Mor.unop_seq, Mor.range_seq, T.unop_eq_range]

/-- A dual of the quotient is the dual subobject. -/
def unopObjIso (S : Sb U) : IsoA S.quot.unop S.unop.obj :=
  (S.proj.monic_unop.mpr S.proj_epic).iso S.unop.incl_monic
    (by rw [range_incl]; exact S.unop_eq_range.symm)

@[simp] theorem unopObjIso_incl (S : Sb U) :
    S.unopObjIso.hom ≫ₐ S.unop.incl = S.proj.unop := Mor.Monic.iso_hom ..

def unopQuotIso (S : Sb U) : IsoA S.obj.unop S.unop.quot :=
  (S.incl.epic_unop.mpr S.incl_monic).iso S.unop.proj_epic
    (by rw [ker_proj]; rfl)

@[simp] theorem incl_unopQuotIso (S : Sb U) :
    S.incl.unop ≫ₐ S.unopQuotIso.hom = S.unop.proj := Mor.Epic.iso_hom ..

end Sb

namespace AF

variable {D : Ac} [Abel D] [Abel D.op]

theorem op_sub_of_exact (F : AF C D) (S : Sb X)
    (h : ExactA (F.map S.incl) (F.map S.proj)) :
    (F.sub S).op = F.op.sub S.op := by
  rw [S.op_eq_range, F.op.sub_range_of_monic (S.proj.monic_op.mpr S.proj_epic),
    sub, Sb.op_range]
  exact (ExactA.op_iff.mpr h).range.symm

theorem Exact.op_sub {F : AF C D} (h : F.Exact) (S : Sb X) :
    (F.sub S).op = F.op.sub S.op :=
  F.op_sub_of_exact S (h S.short).exact

theorem unop_sub_of_exact (F : AF C.op D.op) (S : Sb U)
    (h : ExactA (F.map S.incl) (F.map S.proj)) :
    (F.sub S).unop = F.unop.sub S.unop := by
  rw [S.unop_eq_range, F.unop.sub_range_of_monic (S.proj.monic_unop.mpr S.proj_epic),
    sub, Sb.unop_range]
  exact (ExactA.unop_iff.mpr h).range.symm

theorem Exact.unop_sub {F : AF C.op D.op} (h : F.Exact) (S : Sb U) :
    (F.sub S).unop = F.unop.sub S.unop :=
  F.unop_sub_of_exact S (h S.short).exact

end AF

end OAI.NumberTheory.Langlands

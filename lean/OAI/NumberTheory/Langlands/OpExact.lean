module

public import OAI.NumberTheory.Langlands.AcOp
public import OAI.NumberTheory.Langlands.AFExact
public import OAI.NumberTheory.Langlands.QLinear.QLinear

/-!
# Duality for exactness

These statements allow independent models on C and its opposite. For an
instance on the latter see `AbelOp`.

The objects and morphisms of the opposite are definitionally unchanged,
though rewriting may still prefer explicit op/unop. Avoid double-op
as the generated concrete models do not match; use unop going back.
-/

public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} {D : Ac}
variable {X Y Z : C} {U V W : C.op}

@[simp] theorem Mor.isIso_op (f : Mor X Y) : f.op.IsIso ↔ f.IsIso :=
  ⟨fun ⟨g, h, k⟩ => ⟨g.unop, k, h⟩, fun ⟨g, h, k⟩ => ⟨g.op, k, h⟩⟩

@[simp] theorem Mor.isIso_unop (f : Mor U V) : f.unop.IsIso ↔ f.IsIso :=
  f.unop.isIso_op.symm

@[simp] theorem IsZeroA.op_iff : IsZeroA X.op ↔ IsZeroA X := .rfl
@[simp] theorem IsZeroA.unop_iff : IsZeroA U.unop ↔ IsZeroA U := .rfl

instance [QLinear C] : QLinear C.op where
  isIso_nsmul_aid U n h := (Mor.isIso_op _).mpr (QLinear.isIso_nsmul_aid U.unop n h)

namespace AF

theorem op_obj (F : AF C D) (U : C.op) : F.op U = (F U.unop).op := rfl

theorem op_map (F : AF C D) (f : Mor U V) :
    F.op.map f = (F.map f.unop).op := rfl

theorem unop_obj (F : AF C.op D.op) (X : C) : F.unop X = (F X.op).unop := rfl

theorem unop_map (F : AF C.op D.op) (f : Mor X Y) :
    F.unop.map f = (F.map f.op).unop := rfl

@[simp] theorem unop_op (F : AF C D) : F.op.unop = F := rfl
@[simp] theorem op_unop (F : AF C.op D.op) : F.unop.op = F := rfl

@[simp] theorem faithful_op (F : AF C D) : F.op.Faithful ↔ F.Faithful :=
  ⟨fun h X Y => @h Y.op X.op, fun h U V => @h V.unop U.unop⟩

@[simp] theorem full_op (F : AF C D) : F.op.Full ↔ F.Full :=
  ⟨fun h X Y => @h Y.op X.op, fun h U V => @h V.unop U.unop⟩

@[simp] theorem essSurj_op (F : AF C D) : F.op.EssSurj ↔ F.EssSurj := by
  constructor
  · intro h Y
    obtain ⟨U, ⟨e⟩⟩ := h Y.op
    exact ⟨U.unop, ⟨e.unop.symm⟩⟩
  · intro h V
    obtain ⟨X, ⟨e⟩⟩ := h V.unop
    exact ⟨X.op, ⟨e.op.symm⟩⟩

end AF

variable [Abel C] [Abel C.op]

namespace Mor

@[simp] theorem monic_op (f : Mor X Y) : f.op.Monic ↔ f.Epic :=
  ⟨fun h => epic_of_cancel fun a b => (h.cancel (f := a.op) (f' := b.op)).mp,
   fun h => monic_of_cancel fun a b => (h.cancel (g := a.unop) (g' := b.unop)).mp⟩

@[simp] theorem epic_op (f : Mor X Y) : f.op.Epic ↔ f.Monic :=
  ⟨fun h => monic_of_cancel fun a b => (h.cancel (g := a.op) (g' := b.op)).mp,
   fun h => epic_of_cancel fun a b => (h.cancel (f := a.unop) (f' := b.unop)).mp⟩

@[simp] theorem monic_unop (f : Mor U V) : f.unop.Monic ↔ f.Epic :=
  f.unop.epic_op.symm

@[simp] theorem epic_unop (f : Mor U V) : f.unop.Epic ↔ f.Monic :=
  f.unop.monic_op.symm

end Mor

@[simp] theorem ExactA.op_iff {f : Mor X Y} {g : Mor Y Z} :
    ExactA g.op f.op ↔ ExactA f g := by
  rw [iff_sandwich, iff_sandwich]
  exact ⟨fun ⟨h, k⟩ => ⟨h, fun _ _ l r hl hr => k r.op l.op hr hl⟩,
    fun ⟨h, k⟩ => ⟨h, fun _ _ l r hl hr => k r.unop l.unop hr hl⟩⟩

@[simp] theorem ExactA.unop_iff {f : Mor U V} {g : Mor V W} :
    ExactA g.unop f.unop ↔ ExactA f g :=
  (op_iff (f := g.unop) (g := f.unop)).symm

@[simp] theorem ShortExactA.op_iff {f : Mor X Y} {g : Mor Y Z} :
    ShortExactA g.op f.op ↔ ShortExactA f g :=
  ⟨fun h => ⟨f.epic_op.mp h.epic, ExactA.op_iff.mp h.exact, g.monic_op.mp h.monic⟩,
   fun h => ⟨g.monic_op.mpr h.epic, ExactA.op_iff.mpr h.exact, f.epic_op.mpr h.monic⟩⟩

@[simp] theorem ShortExactA.unop_iff {f : Mor U V} {g : Mor V W} :
    ShortExactA g.unop f.unop ↔ ShortExactA f g :=
  (op_iff (f := g.unop) (g := f.unop)).symm

namespace AF

variable [Abel D] [Abel D.op]

@[simp] theorem exact_op (F : AF C D) : F.op.Exact ↔ F.Exact := by
  constructor
  · intro h X Y Z f g he
    have he' : ShortExactA g.op f.op := ShortExactA.op_iff.mpr he
    exact ShortExactA.op_iff.mp (h he')
  · intro h U V W f g he
    have he' := h (ShortExactA.unop_iff.mpr he)
    exact ShortExactA.op_iff.mpr he'

@[simp] theorem rightExact_op (F : AF C D) : F.op.RightExact ↔ F.LeftExact := by
  constructor
  · intro h X Y Z f g he hf
    obtain ⟨h₁, h₂⟩ := h (ExactA.op_iff.mpr he) (f.epic_op.mpr hf)
    exact ⟨ExactA.op_iff.mp h₁, (F.map f).epic_op.mp h₂⟩
  · intro h U V W f g he hg
    obtain ⟨h₁, h₂⟩ := h (ExactA.unop_iff.mpr he) (g.monic_unop.mpr hg)
    exact ⟨ExactA.op_iff.mpr h₁, (F.map g.unop).epic_op.mpr h₂⟩

@[simp] theorem leftExact_op (F : AF C D) : F.op.LeftExact ↔ F.RightExact := by
  constructor
  · intro h X Y Z f g he hg
    obtain ⟨h₁, h₂⟩ := h (ExactA.op_iff.mpr he) (g.monic_op.mpr hg)
    exact ⟨ExactA.op_iff.mp h₁, (F.map g).monic_op.mp h₂⟩
  · intro h U V W f g he hf
    obtain ⟨h₁, h₂⟩ := h (ExactA.unop_iff.mpr he) (f.epic_unop.mpr hf)
    exact ⟨ExactA.op_iff.mpr h₁, (F.map f.unop).monic_op.mpr h₂⟩

@[simp] theorem exact_unop (F : AF C.op D.op) : F.unop.Exact ↔ F.Exact :=
  F.unop.exact_op.symm

@[simp] theorem leftExact_unop (F : AF C.op D.op) :
    F.unop.LeftExact ↔ F.RightExact := F.unop.rightExact_op.symm

@[simp] theorem rightExact_unop (F : AF C.op D.op) :
    F.unop.RightExact ↔ F.LeftExact := F.unop.leftExact_op.symm

end AF

end OAI.NumberTheory.Langlands

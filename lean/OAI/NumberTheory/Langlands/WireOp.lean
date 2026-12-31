module

public import OAI.NumberTheory.Langlands.WireSys.WireBasic
public import OAI.NumberTheory.Langlands.TensorOp
public import OAI.NumberTheory.Langlands.CutsOp
public import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Opposite wire systems
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Tensor C]

def TensorPP.op {S : PP C} (T : TensorPP S.toRawPP) : TensorPP S.op.toRawPP where
  cyl Y := T.cyl Y.unop
  cyl_top Y := T.cyl_bot Y.unop
  cyl_bot Y := T.cyl_top Y.unop
  cyl_sup Y _ a b := T.cyl_inf Y.unop a b
  cyl_inf Y _ a b := T.cyl_sup Y.unop a b
  cyl_map Y _ _ f a := T.cyl_pre Y.unop f.unop a
  cyl_pre Y _ _ f a := T.cyl_map Y.unop f.unop a
  cyl_nat {X} _ _ g a := (S.gc (X.unop ◁ₐ g.unop) _ _).mp (T.cyl_nat g.unop a)
  cyl_assoc {X} p Y Z :=
    (S.map_hom (tAssoc X.unop Y.unop Z.unop) _).symm.trans
      (T.cyl_assoc p Y.unop Z.unop)
  cyl_unit {X} p := (S.map_hom (tRUnit X.unop) _).symm.trans (T.cyl_unit p)

namespace WireSys

variable (S : WireSys C)

def op : WireSys C.op where
  toRankPP := S.toRankPP.op
  ten := S.ten.op
  len_unit := by
    change S.mass (tUnit C) - S.len (⊥ : S.pred (tUnit C)) = 1
    simp
  len_cyl Y X p := by
    let q : S.pred X.unop := p
    change S.mass (X.unop ⊗ₒ Y.unop) - rk (S.ten.cyl Y.unop q) =
      (S.mass X.unop - rk q) * (S.mass Y.unop - S.len (⊥ : S.pred Y.unop))
    rw [mass_tensor, rk_cyl]
    simp [sub_mul]

/-- Explicit equivalence to avoid instance confusion. -/
def toOp (X : C) : S.pred X ≃ S.op.pred X.op :=
  ⟨fun p => p, fun p => p, fun _ => rfl, fun _ => rfl⟩

variable {X Y : C}

@[simp] theorem toOp_le (p q : S.pred X) : S.toOp X p ≤ S.toOp X q ↔ q ≤ p := Iff.rfl
@[simp] theorem toOp_top (X : C) : S.toOp X ⊤ = ⊥ := rfl
@[simp] theorem toOp_bot (X : C) : S.toOp X ⊥ = ⊤ := rfl
@[simp] theorem toOp_sup (p q : S.pred X) :
    S.toOp X (p ⊔ q) = S.toOp X p ⊓ S.toOp X q := rfl
@[simp] theorem toOp_inf (p q : S.pred X) :
    S.toOp X (p ⊓ q) = S.toOp X p ⊔ S.toOp X q := rfl

@[simp] theorem toOp_map (f : Mor X Y) (p : S.pred X) :
    S.toOp Y (S.map f p) = S.op.pre f.op (S.toOp X p) := rfl
@[simp] theorem toOp_pre (f : Mor X Y) (q : S.pred Y) :
    S.toOp X (S.pre f q) = S.op.map f.op (S.toOp Y q) := rfl

@[simp] theorem rk_toOp (p : S.pred X) :
    rk (S.toOp X p) = S.mass X - rk p := rfl

@[simp] theorem mass_op (X : C) : S.op.mass X.op = S.mass X := by
  simpa using S.rk_toOp (⊥ : S.pred X)

theorem toOp_cyl (p : S.pred X) (Y : C) :
    S.toOp _ (S.ten.cyl Y p) = S.op.ten.cyl Y.op (S.toOp X p) := rfl

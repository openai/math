module

public import OAI.NumberTheory.Langlands.LMSMixed
public import OAI.NumberTheory.Langlands.LMS.Family
public import OAI.NumberTheory.Langlands.LMS.Section

/-!
# Mixed extensions of metric systems
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS

universe u

variable {C : Ac.{u}} [Tensor C] [Rows C] [Rows.MixedData C] {t : Bool}

@[instance_reducible] def unmix (S : LMS (Mixed C) t) : LMS C t where
  Pt A := S A.mix
  complete h A := S.complete h A.mix
  cat h A := S.cat h A.mix
  mass A := S.mass A.mix
  rk_zero A := S.rk_zero A.mix
  act e := S.act e.mix
  sum _ := S.sum (Row.same _ _)
  mul := S.mul
  act_refl x := S.act_refl x
  act_trans e f x := S.act_trans e.mix f.mix x
  act_zero e := S.act_zero e.mix
  act_sum e f _ := S.act_sum e.mix f.mix (Row.same _ _)
  act_sumAssoc _ _ := S.act_sumAssoc (Row.same _ _) (Row.same _ _)
  act_sumComm _ := S.act_sumComm (Row.same _ _)
  sum_zero_zero _ := S.sum_zero_zero (Row.same _ _)
  act_mul e f := S.act_mul e.mix f.mix
  act_mulAssoc := S.act_mulAssoc
  act_mulComm := S.act_mulComm
  act_oneMul := S.act_oneMul
  act_mulOne := S.act_mulOne
  act_sumMul _ := S.act_sumMul (Row.same _ _)
  act_mulSum _ := S.act_mulSum (Row.same _ _)
  mul_zero_zero A B := S.mul_zero_zero A.mix B.mix
  rk_act e := S.rk_act e.mix
  act_shift e := S.act_shift e.mix
  act_mono e := S.act_mono e.mix
  rk_sum h x y := by simpa using! S.rk_sum (Row.same ..) x y
  sum_shift _ := S.sum_shift (Row.same _ _)
  sum_sup _ := S.sum_sup (Row.same _ _)
  rk_mul := S.rk_mul
  shift_mul := S.shift_mul
  mul_sup_left := S.mul_sup_left
  sum_interval _ := S.sum_interval (Row.same _ _)
  gap_shear := S.gap_shear

structure Hull (S : LMS C) where
  sys : LMS (Mixed C)
  emb : S.Embedding sys.unmix
  surj (A) : Function.Surjective (emb.toFun (A := A))
  cone : S.Cone → sys.Cone
  pure : S.Pure → sys.Pure
  sum_surj {A B} (h : Row.Same A B) (h' : A.Sep B) (z : sys h.sum) :
    ∃ x y, z = sys.sum h x y
  split_sum {A B} {h : Row.Same A B} (h' : A.Sep B) {x y} :
    sys.Split (sys.sum h x y) → sys.Split x ∧ sys.Split y
  split_emb {A} (x : S A) : sys.Split (emb x) ↔ S.Split x

/-- Interface for mixed extension. Use after fixing `C` and `[Rows.MixedData C]`. -/
structure HullKit (C : Ac) [Tensor C] [Rows C] [Rows.MixedData C] where
  induction (P : Row (Mixed C) → Prop)
    (pure : ∀ A : Row C, P A.mix)
    (sum : ∀ A B : Row (Mixed C), P A → P B → A.Sep B → P (A + B))
    (iso : ∀ A B : Row (Mixed C), P A → A.Iso B → P B) : ∀ A, P A
  sep_mul [IsLeftCancelMul (Rows.Grade C)] (A : Row C) {B D : Row (Mixed C)} :
    B.Sep D → (A.mix * B).Sep (A.mix * D)
  hull (S : LMS C) : S.Hull
  solar {S T} (R : Solar S T) :
    ∃ f : Solar (hull S).sys (hull T).sys,
      ∀ {A} (x : S A), f ((hull S).emb x) = (hull T).emb (R x)
  extend {S} (p : Section S) :
    ∃ q : Section (hull S).sys, ∀ A : Row C, q A.mix = (hull S).emb (p A)

/-- Main extension theorem (interface). -/
class HullTheory : Prop where
  mixedData (C : Ac.{u}) [Tensor C] [Rows C] [Rows.Mixable C] :
    Nonempty (Rows.MixedData C)
  kit (C : Ac.{u}) [Tensor C] [Rows C] [Rows.MixedData C] :
    Nonempty (HullKit C)

end OAI.NumberTheory.Langlands.LMS

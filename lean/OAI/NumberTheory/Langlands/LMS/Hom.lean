module

public import OAI.NumberTheory.Langlands.LMS.Defs

/-!
# Homomorphisms of local metric systems

Only preservation of basic operations, including lattice operations; no metric or rank
condition.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS

variable {C : Ac} [Tensor C] [Rows C] {t t' : Bool}

structure Hom (S : LMS C t) (T : LMS C t') where
  toFun {A} : S A → T A
  map_zero (A) : toFun (0 : S A) = 0
  map_shift {A} (x : S A) (r : ℝ) : toFun (shift x r) = shift (toFun x) r
  map_act {A B} (e : Row.Iso A B) (x : S A) : toFun (S.act e x) = T.act e (toFun x)
  map_sum {A B} (h : Row.Same A B) (x : S A) (y : S B) :
    toFun (S.sum h x y) = T.sum h (toFun x) (toFun y)
  map_mul {A B} (x : S A) (y : S B) : toFun (S.mul x y) = T.mul (toFun x) (toFun y)
  map_sup {A} (x y : S A) : toFun (x ⊔ y) = toFun x ⊔ toFun y
  map_inf {A} (x y : S A) : toFun (x ⊓ y) = toFun x ⊓ toFun y

variable {S : LMS C t} {T : LMS C t'}

instance : CoeFun (Hom S T) (fun _ => ∀ {A}, S A → T A) :=
  ⟨Hom.toFun⟩

theorem Hom.monotone (f : Hom S T) (A) : Monotone (f.toFun : S A → T A) := fun x y h =>
  sup_eq_right.mp <| (f.map_sup x y).symm.trans (congrArg f.toFun <| sup_eq_right.mpr h)

end OAI.NumberTheory.Langlands.LMS

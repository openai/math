module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Symbol
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Expr

/-! Expressions. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Retune
open CategoryTheory Sites Forms

variable {k l : Type} [Field k] [Field l]

section
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] (s : Bool)

lemma sign_thru {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B] (f : F) (x : A) :
    f (sign s x) = sign s (f x) := by cases s; rfl; exact map_neg ..

@[simp] lemma sign_twice (x : A) : sign s (sign s x) = x := by
  cases s; rfl; exact neg_neg _

@[simp] lemma sign_zero : sign s (0 : A) = 0 := by cases s; rfl; exact neg_zero

lemma sign_add (x y : A) : sign s (x + y) = sign s x + sign s y := by
  cases s; rfl; exact neg_add ..

end

namespace Tune
variable [Points k] [Points l] {e : Retag k l} {neg : Bool}
  (t : Tune e neg) {R S : CommAlgCat.{0} k}
open TensorProduct
variable (d : Deco (e.al R))

def expr : Expr (e.deco d) ≃ₗ[Reals R] Expr d :=
  AlgebraTensorModule.congr (.refl ..) (t.symbol d)

lemma expr_tmul (a : Reals R) (x) :
    t.expr d (a ⊗ₜ[ℚ] x) = (show Reals (e.al R) from a) ⊗ₜ[ℚ] t.symbol d x :=
  AlgebraTensorModule.congr_tmul ..

lemma expr_i (x) :
    t.expr d (Expr.i x) = sign neg (Expr.i (t.expr d x)) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ h k => simp only [map_add,h,k,sign_add]
  | tmul =>
    rw [Expr.i_tmul,expr_tmul,expr_tmul,Expr.i_tmul,symbol_i]
    cases neg; rfl; exact tmul_neg ..

variable {d} {d' : Deco (e.al S)} {f : R ⟶ S}

lemma expr_map (h : (e.deco d).Hom (e.deco d') f) (x) :
    t.expr d' (Expr.map h x) = Expr.map (e.deco_hom.mp h) (t.expr d x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ h k => simp only [map_add,h,k]
  | tmul => rw [Expr.map_tmul,expr_tmul,expr_tmul,Expr.map_tmul,symbol_map]; rfl

namespace Prices
open Filter
variable {t} {b : Budget R} {c : Budget (e.al R)} (h : t.Prices b c) (f)
include h

lemma tail (x r) : b.Tail f x r ↔ c.Tail (e.via f) (t.symbol d' x) r :=
  eventually_congr (Eventually.of_forall fun _ => h.pays ..)

lemma tiny (N x r) : b.Tiny f N x r ↔ c.Tiny (e.via f) N (t.expr d' x) r := by
  unfold Budget.Tiny
  refine short_iff (t.expr d').toAddEquiv fun y =>
    exists_congr fun a => ex_of (t.symbol d').surjective fun u =>
      and_congr .rfl (and_congr (h.tail ..) ?_)
  rw [← (t.expr d').injective.eq_iff, expr_tmul]
  rfl

end Prices
end Tune

end OAI.NumberTheory.Langlands.FundamentalCurve.Retune

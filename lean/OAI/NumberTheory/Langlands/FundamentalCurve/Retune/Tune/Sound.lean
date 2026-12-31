module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Voice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Tune.Small

/-! The canonical voice. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Retune
open CategoryTheory Sites Forms

variable {k l : Type} [Field k] [Field l]

namespace Tune
variable [Points k] [Points l] {e : Retag k l} {neg : Bool}
  (t : Tune e neg) {R S : CommAlgCat.{0} k}
  [HaveOmega k] [HaveOmega l]
  (d : Deco (e.al R)) {d' : Deco (e.al S)} {f : R ⟶ S}
open Deco

def sound : Voice e neg where
  omega := t.forms
  natural := t.forms_natural
  i := t.forms_i
  reals := t.forms_reals
  small := t.small

lemma forms_symbol (x) :
    t.forms d (Symbol.realize x) = Symbol.realize (t.symbol d x) := by
  rw [Symbol.realize_eq, Symbol.realize_eq, forms_realize, expr_tmul]

lemma transports : t.Transports t.sound := by
  intro _ d x y h
  have : t.symbol d x = y := Symbol.ext _ _ h
  subst y
  exact t.forms_symbol ..

variable {t} {v : Voice e neg} (h : t.Transports v)

include h

lemma Transports.expr (x) :
    v.omega d (Expr.realize x) = Expr.realize (t.expr d x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ p q => simp only [map_add,p,q]
  | tmul _ y =>
    rw [expr_tmul, Expr.realize_tmul, Expr.realize_tmul, v.reals, h d y (t.symbol d y) (fun _ => rfl)]

theorem Transports.sound : v = t.sound := by
  ext R d x
  refine verify d x fun _ _ _ u w p => ?_
  rw [← v.natural u, ← t.sound.natural u, ← p, h.expr]
  exact (t.forms_realize ..).symm

end Tune

end OAI.NumberTheory.Langlands.FundamentalCurve.Retune

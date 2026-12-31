module

public import OAI.NumberTheory.Langlands.LatticeModifications.Year
public import OAI.NumberTheory.Langlands.LatticeModifications.Written

/-!
# Sales of plain rectangles
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Dust Supply
open scoped Ac

variable {N K : Ac.{0}} [Tensor N] [Tensor K] {T : Tray} {A B C : Tokens}

namespace Supply.Written

variable {b : Book N Badge} {r : Graded N (Token → ℤ)}

lemma page_base (w : Written T b r) (h : A ⊆ T.kit.tokens) (p : A.Plain) :
    r.v (deg A) = b.v (T.base A) := by
  rw [p.base]
  exact w.page h p

lemma mul_base (w : Written T b r) (c : CatWords A B C) (h : C ⊆ T.kit.tokens) (p : C.Plain) :
    ArrowEq (r.mul c.add) (b.mul (T.base A) (T.base B) (T.base C)) := by
  have l : A.Plain := fun _ a => p _ (c.left a)
  have r' : B.Plain := fun _ a => p _ (c.right a)
  rw [p.base, l.base, r'.base]
  exact w.mul c h p

variable {m : Mill K Badge} {G : TFun K N} {g : Chart m G}
  (w : Written T g.book (g.gear T))

include w

lemma bill_base (h : A ⊆ T.kit.tokens) (p : A.Plain) :
    ArrowEq (g.bill T A) (g.π (T.base A)) := by
  have e : (g.base (T.base A)).v = _ := (w.page_base h p).symm
  rw [Chart.bill, dite_eq_left e]
  exact castArrow_arrowEq ..

lemma bill_cat (names : T.Names) (q : g.Quotient T.badges)
    (c : CatWords A B C) (h : C ⊆ T.kit.tokens) (p : C.Plain) :
    (m.b.map G).mul (T.base A) (T.base B) (T.base C) ≫ₐ g.bill T C =
      g.bill T A ⊗ₐ g.bill T B ≫ₐ (g.gear T).mul c.add := by
  have l : A.Plain := fun _ a => p _ (c.left a)
  have r' : B.Plain := fun _ a => p _ (c.right a)
  have d : CatWords (T.base A) (T.base B) (T.base C) := by
    rw [p.base, l.base, r'.base]
    exact c.pay
  exact ArrowEq.transfer
    ((ArrowEq.refl _).seq (w.bill_base h p))
    (((w.bill_base (c.left.trans h) l).tensor (w.bill_base (c.right.trans h) r')).seq
      (w.mul_base c h p))
    (q.mul d (names.base_sub h))

end Supply.Written

lemma Costume.Ready.bill_cat {E : Costumer K} {S : Script} {x : Costume E S}
    (r : x.Ready) {a : S.Record} (s : a.Sound)
    (w : Written a.tray (x.chart a).book (x.gear a))
    (c : CatWords A B C) (h : C ⊆ a.tray.kit.tokens) (p : C.Plain) :
    ((E.mill a.tray).b.map x.wire).mul (a.tray.base A) (a.tray.base B) (a.tray.base C)
        ≫ₐ x.bill a C = x.bill a A ⊗ₐ x.bill a B ≫ₐ (x.gear a).mul c.add :=
  w.bill_cat s.names (r.valid a s).quotient c h p

end OAI.NumberTheory.Langlands.LatticeModifications

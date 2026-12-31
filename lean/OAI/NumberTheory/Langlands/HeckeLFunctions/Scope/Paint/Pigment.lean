module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Paint
public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Paint.PaintCost

/-!
# Pole identities required from valid bases
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Paint

open ArithmeticIntersections Arith
open scoped Ac ENNReal

variable {C : Ac.{0}} [Tensor C] {S : Scope C} {R : Arith}
  (P : S.Paint R) {X Y Z : C}

structure Pigment (R : Arith) : Prop where
  add {X Y : R.G} (A : Form X) (B : Form Y) (f g : Mor X Y) :
    A.pole B (f + g) ≤ A.pole B f + A.pole B g
  inv {X Y : R.G} (A : Form X) (B : Form Y) (e : IsoA X Y) :
    A.deg = B.deg → B.pole A e.inv = A.pole B e.hom
  tensor {X Y Z : R.G} (A : Form X) (B : Form Y) (D : Form Z)
      (f : Mor X Y) (hz : 0 < R.rank Z) (hd : D.deg = 0) :
    (A.tensor D).pole (B.tensor D) (f ▷ₐ Z) = A.pole B f * ENNReal.ofReal (R.rank Z)

class Palette : Prop where
  pigment (B : Base) [B.Valid] : Pigment B.R

structure Air (b : S.Beam) : Prop where
  cont : b.action.IsContinuous
  fix {X Y : C} (z) {f : S.A X Y} : b.cost f = 0 → b.tr z f = f
  scale {X Y : C} (z) (f : S.A X Y) :
    b.cost (b.tr z f) = ENNReal.ofReal (TimeGroup.scale z) * b.cost f

lemma mass (X) : S.sys.mass X = R.rank (P.bundle X).gen :=
  (P.emb.mass_eq X).trans ((len R.G).sb_top _)

theorem beam [R.Coherent] (g : Pigment R) (h : P.Gray)
    {b : S.Beam} (a : Air b) (m : P.Match b) : b.Valid where
  map f := (m _).trans (h.cost_map f)
  add f f' := by
    erw [m,m,m, ← h.pole, ← h.pole, ← h.pole, arr, P.eval.map_add]
    exact g.add ..
  seq f f' := by
    rw [m,m,m]
    exact h.cost_seq f f'
  inv {X Y} e := by
    rw [m,m, ← h.pole, ← h.pole]
    exact g.inv _ _ (P.eval.iso e) ((h.deg X).trans (h.deg Y).symm)
  whisker f Z hz := by
    rw [mass P] at hz
    rw [m,m,h.whisker, ← h.pole, mass P]
    exact g.tensor _ _ _ _ hz (h.deg Z)
  lsc U hf := by simp_rw [m]; exact P.cost_lsc U hf
  cont := a.cont
  fix := a.fix
  scale := a.scale

end OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Paint

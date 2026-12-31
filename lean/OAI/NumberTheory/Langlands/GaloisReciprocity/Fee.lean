module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Rack
public import OAI.NumberTheory.Langlands.RankedDegree

/-!
# Screen fees

A nonnegative cost whose negative is a degree on cuts. Units total
(real or +∞), not probability-normalized even though ranks are.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

structure Fee {S : Static} (X : Screen S) where
  total : ℝ
  degree (A : Alphabet) : Degree (X.Cut A)
  nonpos {A} (x : X.Cut A) : degree A x ≤ 0
  degree_push {A B} (f : Port A B) (x : X.Cut A) :
    degree B (X.push f x) = degree A x
  static {A} (d : S.Cut A) :
    -degree A (X.st d) = ↑(rk d * total : ℝ)

namespace Fee

variable {S : Static} {X : Screen S} (p : Fee X) {A B : Alphabet}

/-- Fee of a cut. -/
def bill (x : X.Cut A) : EReal := -p.degree A x

theorem bill_nonneg (x : X.Cut A) : 0 ≤ p.bill x :=
  EReal.neg_nonneg.mpr (p.nonpos x)

@[simp] theorem bill_bot : p.bill (⊥ : X.Cut A) = 0 := by simp [bill]

@[simp] theorem bill_push (f : Port A B) (x : X.Cut A) :
    p.bill (X.push f x) = p.bill x := by rw [bill, bill, p.degree_push]

theorem bill_st (d : S.Cut A) :
    p.bill (X.st d) = ↑(rk d * p.total : ℝ) := p.static d

@[simp] theorem bill_top : p.bill (⊤ : X.Cut A) = ↑p.total := by
  simpa using p.bill_st (⊤ : S.Cut A)

theorem total_nonneg : 0 ≤ p.total := by
  simpa using p.bill_nonneg (⊤ : X.Cut finiteKit.unit)

theorem bill_submod (x y : X.Cut A) :
    p.bill (x ⊔ y) + p.bill (x ⊓ y) ≤ p.bill x + p.bill y := by
  unfold bill
  simp only [← sub_eq_add_neg]
  rw [← EReal.neg_add, ← EReal.neg_add]
  · exact EReal.neg_le_neg_iff.mpr ((p.degree A).supermod x y)
  all_goals simp

end Fee

end OAI.NumberTheory.Langlands.GaloisReciprocity

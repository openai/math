module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Board

/-!
# Differences on cells and lex cells
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}
variable [Abel N] [Measured N] [Measured C] [TensorMeasured C] [Booth S]

variable {X Z : C} {a b : Sb X} {c d : Sb Z}
variable {s : Sheet S X} {t : Sheet S Z}

def face (a b : Sb X) (c d : Sb Z) :=
  a.tensor d ⊔ b.tensor c

def strip (a b : Sb X) (c : Sb Z) :=
  b.tensor c ⊔ a.tensor ⊤

lemma bFace (ha : s.reg a) (hb : s.reg b) (hc : t.reg c) (hd : t.reg d) :
    (s.tensor t).reg (face a b c d) := bSup (bTensor ha hd) (bTensor hb hc)

lemma bStrip (ht : Board t) (ha : s.reg a) (hb : s.reg b) (hc : t.reg c) :
    (s.tensor t).reg (strip a b c) := bSup (bTensor hb hc) (bTensor ha ht.top)


private lemma blockAux {i j : Type} (x y z w : ℝ)
    (a b : M.Sq i) (c d : M.Sq j) :
    Matrix.fromBlocks (w • b) 0 0 (y • d) -
      (Matrix.fromBlocks (w • a) 0 0 (x • d)
        + Matrix.fromBlocks (z • b) 0 0 (y • c)
        - Matrix.fromBlocks (z • a) 0 0 (x • c)) =
      Matrix.fromBlocks ((w-z) • (b-a)) 0 0 ((y-x) • (d-c)) := by
  simp only [smul_sub,sub_smul]
  ext (_|_) (_|_) : 2 <;> simp <;> abel

namespace Board

variable (hs : Board s) (ht : Board t) (ha : s.reg a) (hb : s.reg b)
    (hc : t.reg c) (hd : t.reg d) (h : a ≤ b) (k : c ≤ d)
include hs ht ha hb hc hd h k

lemma diffFace :
    (s.tensor t).g (b.tensor d) - (s.tensor t).g (face a b c d) =
      Matrix.fromBlocks ((rk d - rk c) • (s.g b - s.g a)) 0 0
        ((rk b - rk a) • (t.g d - t.g c)) := by
  rw [face,bStripe ha hb hc hd h k,
    hs.block ht ha hd, hs.block ht hb hc, hs.block ht hb hd, hs.block ht ha hc]
  exact blockAux ..

omit hs in
lemma stripFace :
    (s.tensor t).g (strip a b d) - (s.tensor t).g (strip a b c) =
      (s.tensor t).g (b.tensor d) - (s.tensor t).g (face a b c d) := by
  rw [strip, sup_comm, bStripe ha hb hd ht.top h le_top,
    strip, sup_comm, bStripe ha hb hc ht.top h le_top, face,
    bStripe ha hb hc hd h k]
  abel

lemma diffStrip :
    (s.tensor t).g (strip a b d) - (s.tensor t).g (strip a b c) =
      Matrix.fromBlocks ((rk d - rk c) • (s.g b - s.g a)) 0 0
        ((rk b - rk a) • (t.g d - t.g c)) :=
  (ht.stripFace ha hb hc hd h k).trans (hs.diffFace ht ha hb hc hd h k)

end Board

lemma rectTensor (a : Sb X) (d : Sb Z) :
    (Sb.pair X Z).rect a d = a.tensor d := by rw [Sb.tensor_eq_inf]; rfl

lemma sizeTensor (a : Sb X) (d : Sb Z) :
    rk (a.tensor d) = rk a * rk d := by rw [← rectTensor, IndepPair.rk_rect]

lemma meetTensor (a b : Sb X) (d c : Sb Z) :
    a.tensor d ⊓ b.tensor c = (a ⊓ b).tensor (d ⊓ c) := by
  simp only [← rectTensor, IndepPair.rect_inf_rect]

lemma sizeFace (h : a ≤ b) (k : c ≤ d) :
    rk (b.tensor d) - rk (face a b c d) =
      (rk b - rk a) * (rk d - rk c) := by
  have r := rk_sup_add_rk_inf (a.tensor d) (b.tensor c)
  rw [meetTensor, inf_eq_left.mpr h, inf_eq_right.mpr k,
    sizeTensor, sizeTensor, sizeTensor] at r
  rw [face,sizeTensor]
  linarith

lemma sizeStrip (h : a ≤ b) (c d : Sb Z) :
    rk (strip a b d) - rk (strip a b c) = (rk b - rk a) * (rk d - rk c) := by
  have h₁ := sizeFace h (le_top (a := c))
  have h₂ := sizeFace h (le_top (a := d))
  simp only [face,sup_comm (a.tensor _)] at h₁ h₂
  unfold strip
  linarith

lemma infStrip (h : a ≤ b) (k : c ≤ d) :
    b.tensor d ⊓ strip a b c = face a b c d := by
  rw [strip, inf_comm,
    sup_inf_assoc_of_le _ (Sb.tensor_mono le_rfl k), meetTensor,
    inf_eq_left.mpr h, top_inf_eq, sup_comm]
  rfl

omit [Measured C] [TensorMeasured C] in
lemma supStrip (a b : Sb X) (k : c ≤ d) :
    b.tensor d ⊔ strip a b c = strip a b d := by
  rw [strip, ← sup_assoc, sup_eq_left.mpr (Sb.tensor_mono le_rfl k)]
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

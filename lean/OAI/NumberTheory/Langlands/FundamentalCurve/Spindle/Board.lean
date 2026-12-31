module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sheet
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Stability
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Positive

/-!
# Regular-cut calculus on an embedded board

Here we do not need the passive splitting; just regularity and
monicity. In particular the whole room can be used too.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open CategoryTheory.Langlands

open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable {X Z : C} {s : Sheet S X} {t : Sheet S Z}

structure Board (s : Sheet S X) : Prop where
  monic : s.inc.Monic
  top : s.reg ⊤

lemma pushBoard [TensorExact C] (s : Sheet S X) (t : Sheet S Z) (a d) :
    (s.tensor t).inc.push (a.tensor d) = S.rect (s.inc.push a) (t.inc.push d) := by
  simp only [Sheet.tensor,Mor.seq_push,Sb.push_tensor]
  rfl

variable [Abel N] [Measured N] [Measured C] [TensorMeasured C]

/-- Background laws for the vertical degree. -/
class Booth (S : Stage M N C) : Prop where
  laws : S.Laws
  stable : S.Stable

variable [Booth S] {a b : Sb X} {c d : Sb Z}

lemma bSup (ha : s.reg a) (hb : s.reg b) : s.reg (a ⊔ b) := by
  rw [Sheet.reg,Mor.push_sup]
  exact Booth.laws.regular_sup ha hb

lemma bBot (s : Sheet S X) : s.reg ⊥ := by
  rw [Sheet.reg,Mor.push_bot]
  exact Booth.laws.regular_bot ..

lemma bZero (s : Sheet S X) : s.g ⊥ = 0 := by
  rw [Sheet.g,Mor.push_bot]
  exact Booth.laws.g_bot ..

lemma bHerm (ha : s.reg a) : (s.g a).IsHermitian :=
  Booth.laws.herm ha

lemma bTensor (ha : s.reg a) (hd : t.reg d) :
    (s.tensor t).reg (a.tensor d) := by
  rw [Sheet.reg,pushBoard]
  exact Booth.laws.regular_rect ha hd

lemma bStripe (ha : s.reg a) (hb : s.reg b) (hc : t.reg c) (hd : t.reg d)
    (h : a ≤ b) (k : c ≤ d) :
    (s.tensor t).g (a.tensor d ⊔ b.tensor c) =
      (s.tensor t).g (a.tensor d) + (s.tensor t).g (b.tensor c) -
        (s.tensor t).g (a.tensor c) := by
  simp only [Sheet.g, Mor.push_sup, pushBoard]
  exact Booth.stable.stripe ha hb hc hd (s.inc.push_mono h) (t.inc.push_mono k)

namespace Board

variable (hs : Board s)
include hs

lemma tensor (ht : Board t) : Board (s.tensor t) where
  monic := (hs.monic.tensor ht.monic).seq (S.join ..).hom_monic
  top := by simpa using bTensor hs.top ht.top

lemma inf (ha : s.reg a) (hb : s.reg b) : s.reg (a ⊓ b) := by
  rw [Sheet.reg,hs.monic.push_inf]
  exact Booth.laws.regular_inf ha hb

lemma supMod (ha : s.reg a) (hb : s.reg b) {P : M.Sq s.slot} (h : M.PSD P) :
    M.eval (s.g a) P + M.eval (s.g b) P ≤
      M.eval (s.g (a ⊔ b)) P + M.eval (s.g (a ⊓ b)) P := by
  simp only [Sheet.g, Mor.push_sup, hs.monic.push_inf]
  exact Booth.laws.supermod ha hb h

omit [Abel N] [Measured N] [TensorMeasured C] [Booth S] in
lemma rkPush (a) : rk (s.inc.push a) = rk a :=
  (len C).sb_push_monic hs.monic a

lemma block (ht : Board t) (ha : s.reg a) (hd : t.reg d) :
    (s.tensor t).g (a.tensor d) =
      Matrix.fromBlocks (rk d • s.g a) 0 0 (rk a • t.g d) := by
  rw [Sheet.g, pushBoard]
  simpa only [hs.rkPush, ht.rkPush] using! Booth.laws.g_rect ha hd


lemma diamond (ha : s.reg a) (hb : s.reg b)
    (h : s.g a - s.g (a ⊓ b) = s.g (a ⊔ b) - s.g b)
    {x : Sb X} (hx : s.reg x) (le : a ⊓ b ≤ x) (ge : x ≤ a) :
    s.g x - s.g (a ⊓ b) = s.g (x ⊔ b) - s.g b := by
  refine M.ext_square ((bHerm hx).sub (bHerm (hs.inf ha hb)))
    ((bHerm (bSup hx hb)).sub (bHerm hb)) ?_
  intro v
  have h' := congrArg (fun g => M.eval g (M.square v)) h
  simp only [M.sub_eval,LinearMap.sub_apply] at h' ⊢
  have H := hs.supMod hx hb (M.psd_square v)
  rw [show x ⊓ b = a ⊓ b from (inf_le_inf_right b ge).antisymm
    (le_inf le inf_le_right)] at H
  have K := hs.supMod (bSup hx hb) ha (M.psd_square v)
  rw [sup_inf_assoc_of_le _ ge, inf_comm b a, sup_eq_left.mpr le,
    sup_right_comm x, sup_eq_right.mpr ge] at K
  linarith

end Board
end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

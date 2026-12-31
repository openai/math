module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk.Motion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormUnit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Trade
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrictBasic

/-!
# Step on a desk: existential motion
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk
open ArithmeticIntersections Arith FundamentalCurve Pairing
open scoped Ac
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level} {ι : Type}
variable {n : ℕ} {K : Kit B.k} {b : Bunch K.G.Z n} {J P : Type}
variable {D : Desk L ι J K b P} {X Y : L.Spool} {ℓ : L.H.TorsionLength}
variable {F G H : J → Arith.Form X.gen} {r : ℝ} {p q : P}
@[expose] public section

def Step (D : Desk L ι J K b P) (ℓ : L.H.TorsionLength) (X : L.Spool)
    (F G : J → Arith.Form X.gen) (p q : P) (r : ℝ) : Prop :=
  ∃ u, D.Motion ℓ F G u p q r

namespace Step

lemma symm (h : D.Step ℓ X F G p q r) : D.Step ℓ X G F q p r := by
  obtain ⟨u,h⟩ := h
  refine ⟨u⁻¹,h.upper,?_,fun j => (h.cost j).symm⟩
  rw [inv_inv]; exact h.lower

lemma wr (h : D.Step ℓ X F G p q r) (t : ℓ.Tariff) (hy : Y.Pos)
    (I : J → Arith.Form Y.gen) :
    D.Step ℓ (X.tensor Y) (fun j => (F j).tensor (I j)) (fun j => (G j).tensor (I j))
      p q r := by
  obtain ⟨_,h⟩ := h
  exact ⟨_,h.pad t hy I⟩

lemma wl (h : D.Step ℓ X F G p q r) (t : ℓ.Tariff) (hy : Y.Pos)
    (I : J → Arith.Form Y.gen) :
    D.Step ℓ (Y.tensor X) (fun j => (I j).tensor (F j)) (fun j => (I j).tensor (G j))
      p q r := by
  obtain ⟨u,h⟩ := h
  exact ⟨Units.map (onOp (Y.wl X)).toMonoidHom u,h.lower.later (.wl1 X hy),
    h.upper.later (.wl1 X hy),fun j => (h.cost j).wl t _⟩

variable [AddCommMonoid P] [LE P]

lemma trans (hd : D.Ready) (t : ℓ.Tariff) (h : D.Step ℓ X F G p q r)
    {p' q' r'} (k : D.Step ℓ X G H p' q' r') :
    D.Step ℓ X F H (p+p') (q+q') (r+r') := by
  obtain ⟨u,h⟩ := h
  obtain ⟨v,k⟩ := k
  rw [add_comm p]
  refine ⟨v*u,k.lower.mul hd.market h.lower,?_,fun j => ?_⟩
  · rw [mul_inv_rev]
    exact h.upper.mul hd.market k.upper
  · rw [add_mul]
    exact (h.cost j).trans t (k.cost j)

lemma mono (h : D.Step ℓ X F G p q r) (hd : D.Ready)
    {p' q'} (hp : p' ≤ p) (hq : q' ≤ q) :
    D.Step ℓ X F G p' q' r := by
  obtain ⟨u,h⟩ := h
  exact ⟨u,h.lower.mono hd.market hp,h.upper.mono hd.market hq,h.cost⟩

omit [AddCommMonoid P] [LE P] in
lemma via (i : J → IsoA X.gen X.gen)
    (h : D.m.Lower (X := X) (fun j => KEnd.hom.symm (i j).hom) p)
    (k : D.m.Lower (X := X) (fun j => KEnd.hom.symm (i j).inv) q)
    (c : ∀ j, ℓ.Within (F j) (G j) (i j) (r * D.weight j)) :
    D.Step ℓ X F G p q r := by
  let u : (Op J X)ˣ := ⟨fun j => KEnd.hom.symm (i j).hom,fun j => KEnd.hom.symm (i j).inv,
    funext fun j => (i j).inv_hom,funext fun j => (i j).hom_inv⟩
  exact ⟨u,h,k,c⟩

lemma neutral (hd : D.Ready) (t : ℓ.Tariff) {i : IsoA X.gen X.gen}
    (hi : X.h.form.reframe i = X.h.form) (h : ∀ j, (F j).reframe i = G j) :
    D.Step ℓ X F G 0 0 0 := by
  rw [Form.reframe_eq_iff, Bundle.integral_form, Bundle.integral_form] at hi
  have k (x : X.End) (hx : X.h.Integral X.h (KEnd.hom x)) :=
    hd.market.lower_cash (hd.cash (hd.back.const hx.strict))
  refine via (fun _ => i) (k _ hi.1) (k _ hi.2) (fun j => ?_)
  rw [zero_mul]
  exact .of_reframe t (h j)

lemma swap (hd : D.Ready) (t : ℓ.Tariff) (F G : J → Arith.Form X.gen)
    (I : J → Arith.Form Y.gen) :
    D.Step ℓ (X.tensor (X.tensor Y))
      (fun j => (F j).tensor ((G j).tensor (I j)))
      (fun j => (G j).tensor ((F j).tensor (I j))) 0 0 0 := by
  let a := tAssoc X.gen X.gen Y.gen
  have e (f g : Arith.Form X.gen) (k : Arith.Form Y.gen) :
      (f.tensor (g.tensor k)).reframe (a.symm.trans (((tBraid _ _).tensor (.refl _)).trans a)) =
        (g.tensor (f.tensor k)) := by
    rw [← Form.reframe_tAssoc, ← Form.reframe_trans, ← IsoA.trans_assoc]
    unfold a
    rw [IsoA.self_trans_symm, IsoA.refl_trans, Form.reframe_trans,
      ← Form.tensor_reframe_left, Form.reframe_tBraid, Form.reframe_tAssoc]
  refine neutral hd t ?_ fun j => e (F j) (G j) (I j)
  have h := e X.h.form X.h.form Y.h.form
  rw [Bundle.tensor_form, Bundle.tensor_form] at h
  exact h

end Step
end
end OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk

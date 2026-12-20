/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.WFlags.Lift
public import OAI.NumberTheory.RankCircuits.WFlags.Basic
public import OAI.NumberTheory.RankCircuits.Square.WC.Grade

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

namespace Square.Curve.Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X Y : C.Obj} {X' Y' : HPrime → H.Obj} {p : HPrime}
  (a : W.Bundle X X') (b : W.Bundle Y Y')

variable [C.Compact] (F B : X.Flag)

omit [C.Compact] in
@[simp] theorem dg_zero (k : t.Speed := t.fast) : a.dg 0 k = 0 := by
  rw [dg,Flag.lift_zero]

@[simp] theorem dg_const (x mx) (k : t.Speed := t.fast) :
    a.dg (X.const x mx) k = G.res x * a.vol k := by
  have : Legal X' := a.legal_hot
  rw [dg,Flag.lift_const ..,a.d_top k,a.d_bot k,sub_zero]

@[simp] theorem dg_scale (x mx) (k : t.Speed := t.fast) :
    a.dg (F.scale x mx) k = max (G.res x) 0 * a.dg F k := by
  have : Legal X' := a.legal_hot
  exact F.lift_scale _ x mx

@[simp] theorem dg_shift (x mx) (k : t.Speed := t.fast) :
    a.dg (F.shift x mx) k = a.dg F k + G.res x * a.vol k := by
  have : Legal X' := a.legal_hot
  rw [dg,Flag.lift_shift _ _ x mx,a.d_top k,a.d_bot k,sub_zero]
  rfl

variable [W.Graded]

theorem liftSpec (k : t.Speed := t.fast) :
    LiftSpec t.h (fun u => a.d u k) k.rate where
  mono := t.gaps.2.2.le
  legal_f := by have : Legal X' := a.legal_hot; legal
  super u v := by rtrop only [t.gaps,a.super u v k]
  lip u v := a.d_lip u v k
  nonneg := by rtrop
  bound := by rtrop [a.mod_dim]

theorem dg_lip (k : t.Speed := t.fast) :
    |a.dg F k - a.dg B k| ≤ k.rate * F.d₁ B :=
  F.lift_lip B _ _ (a.liftSpec k).lip (a.liftSpec k).legal_f

variable {F B}

theorem mod_dg (hf : F.Fits t.h) (k : t.Speed := t.fast) : t.h.Mod (a.dg F k) := by
  obtain ⟨b,_,m,hb⟩ := hf.bound
  have e := a.dg_lip F 0 k
  rw [a.dg_zero k,sub_zero] at e
  rtrop [hf,hb.d₁_zero,a.mod_dim,F.d₁_nonneg 0]

theorem dg_sort (hf : F.Fits t.h) (hb : B.Fits t.h) (k : t.Speed := t.fast) :
    a.dg F k + a.dg B k ≤ₐ[G.res t.h.v] a.dg (F ⊓ B) k + a.dg (F ⊔ B) k :=
  (a.liftSpec k).sort hf hb

theorem dg_add (hf : F.Fits t.h) (hb : B.Fits t.h) (k : t.Speed := t.fast) :
    a.dg F k + a.dg B k ≤ₐ[G.res t.h.v] a.dg (F + B) k :=
  (a.liftSpec k).add hf hb

theorem dg_seg (hf : F.Fits t.h) (hb : B.Fits t.h) {u : ℝˢ}
    (l : 0 ≤ u) (r : u ≤ 1) (k : t.Speed := t.fast) :
    (1-G.res u) * a.dg F k + G.res u * a.dg B k ≤ₐ[G.res t.h.v] a.dg (F.seg B u) k :=
  (a.liftSpec k).seg hf hb l r

end Square.Curve.Bundle
end OAI.NumberTheory.RankCircuits

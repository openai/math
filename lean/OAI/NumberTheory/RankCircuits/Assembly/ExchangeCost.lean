/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Exchange
public import OAI.NumberTheory.RankCircuits.Assembly.DuoGrade
public import OAI.NumberTheory.RankCircuits.Assembly.Indicator
public import OAI.NumberTheory.RankCircuits.Square.WC.Pole

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth
open HX HX.Obj
set_option synthInstance.maxSize 4096


namespace Square.Curve.Bundle

open Assembly.Exchange

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {c : Curve C H t}
variable {V W : C.Obj} {V' W' : HPrime → H.Obj}
variable [C.Compact]
variable (a : c.Bundle V V') (b : c.Bundle W W')

theorem dg_indicator (v : V.Sub) (s : t.Speed := t.fast) :
    a.dg v.flag s = a.d v s := by
  have : Legal V' := a.legal_hot
  rw [dg,v.indicator_lift _,d_bot _ s,sub_zero]

variable [c.Graded]
variable {X : V.Flag} {Y : W.Flag} {Z : (V ×ₕ W).Flag} {k : ℝˢ}

theorem dg_exchange (x : X.Fits t.h) (y : Y.Fits t.h) (z : Z.Fits t.h)
    (p : 0 ≤ k) (m : t.h.Mod k) (s : t.Speed := t.fast) :
    a.dg X s + b.dg Y s ≤ₐ[G.res t.h.v]
      a.dg (fst X Y Z k) s + b.dg (snd X Y Z k) s +
        G.res k * (a.vol s + b.vol s - 2*(a ×ᵥ b).dg Z s) := by
  have x1 : (X.shift (-(2*k))).Fits t.h := x.shift (by trop)
  have y1 : (Y.shift (-k)).Fits t.h := y.shift m.neg
  have z1 : (Z.scale (2*k)).Fits t.h := z.scale (by trop)


  have h := a.dg_prod b x1 y1 s
  have i := (a ×ᵥ b).dg_add (x1.prod y1) z1 s
  have e := a.dg_left_right b ((x1.prod y1).add z1) s
  have kp : max (G.res (2*k)) 0 = 2*G.res k := by rtrop
  rw [dg_scale _ _ _ _ s,kp] at i
  rw [dg_shift _ _ _ _ s,dg_shift _ _ _ _ s,
    show G.res (-(2*k)) = -(2*G.res k) from by rtrop,Scale.res_neg] at h
  unfold fst snd Assembly.Exchange.pair Assembly.Exchange.base
  rw [dg_shift _ _ _ _ s]
  trop +ring only [h,i,e]


theorem dg_exchange_iso (x : X.Fits t.h) (y : Y.Fits t.h) (u : V ≃ₕ W)
    (p : 0 < k) (m : t.h.Mod k) (s : t.Speed := t.fast) :
    a.dg X s + b.dg Y s ≤ₐ[G.res t.h.v]
      a.dg (X.shift (-k) ⊔ u.symm.move Y ⊓ X.shift k) s +
      b.dg (Y.shift (-k) ⊔ u.move X ⊓ Y.shift k) s +
        G.res k * (a.pole b u.hom s + b.pole a u.symm.hom s) := by
  have z := u.graph.flag_within.fits t.h.mod_zero t.h.mod_one
  have e := a.dg_exchange b x y z p.le m s
  rw [fst_eq X Y u p,snd_eq X Y u p,dg_indicator _ _ s] at e
  have l : a.vol s + b.vol s - 2*(a ×ᵥ b).d u.graph s =ₐ[G.res t.h.v]
      a.pole b u.hom s + b.pole a u.symm.hom s := by
    have i := a.pole_inverse b u.hom u.symm.hom (by ext; simp) (by ext; simp) s
    unfold pole at *
    rtrop only [t.gaps,i]

  exact e.trans (.add (.refl _) (l.mul_left (by rtrop)).le)

theorem dg_relative {X' : V.Flag} (x : X.Fits t.h) (h : X'.Nudged X k) (u : V ≃ₕ W)
    (p : 0 < k) (m : t.h.Mod k) (s : t.Speed := t.fast) :
    |(b.dg (u.move X') s - b.dg (u.move X) s) - (a.dg X' s - a.dg X s)| ≤ₐ[G.res t.h.v]
      G.res k * (a.pole b u.hom s + b.pole a u.symm.hom s) := by
  have x' : X'.Fits t.h :=
    let ⟨_,ma,ba⟩ := x; (h.box ba).fits (ma.add m)
  have step {Q R : V.Flag} (q : Q.Fits t.h) (r : R.Fits t.h) (n : R.Nudged Q k) :
      a.dg Q s + b.dg (u.move R) s ≤ₐ[G.res t.h.v] a.dg R s + b.dg (u.move Q) s +
        G.res k * (a.pole b u.hom s + b.pole a u.symm.hom s) := by
    have rr : (u.move R).Fits t.h := r.map u.cutMap
    have n' := n.move u
    have e := a.dg_exchange_iso b q rr u p m s
    rwa [u.symm_move_move,inf_of_le_left n.le_shift,sup_of_le_right n.symm.shift_le,
      inf_of_le_left n'.symm.le_shift,sup_of_le_right n'.shift_le] at e
  trop only [step x x' h,step x' x h.symm]

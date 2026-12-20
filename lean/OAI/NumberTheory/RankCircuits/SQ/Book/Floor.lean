/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Book.Bellman

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck}
variable {x C : ℝˢ} {Z : k.space.Sub}

theorem Regular.source_up (h : k.Regular C Z) (w : k.Pane x)
    {U} (le : k.source x Z ≤ U) :
    (z.sec x).d U ≤ₐ[k.T.v]
      ((z.sec x).d (k.source x Z) + z.G.res C * (U.dim - (k.source x Z).dim)).val := by
  have stop : (z.ev k.B x).stop U Z = k.source x Z := inf_eq_right.mpr le
  let P := (z.ev k.B x).pass U Z
  have gap : Z.delta P = U.dim - (k.source x Z).dim := by
    rw [← stop, Sub.delta_eq,sup_eq_right.mpr (show Z ≤ P from le_sup_right),
      inf_eq_left.mpr (show Z ≤ P from le_sup_right)]
    cash only [(z.ev k.B x).dim_stop_pass U Z]
  have bound := Bank.sky_slope h P
  rw [gap] at bound
  have g := w.eval_bill.grade U Z
  rw [stop] at g
  xrtrop +zetaDelta (tier := 0) only [bound,g]

/-- Adding a drift of Z on top costs negligibly. -/
theorem Regular.increase (h : k.Regular C Z) (w : k.Pane x) {P} (le : Z ≤ P) :
    let Q := P ⊔ w.spin.image Z
    (k.sky.d P - z.G.res C * P.dim).val ≤ₐ[k.T.v] (k.sky.d Q - z.G.res C * Q.dim).val := by
  let Y := w.spin.image Z
  have e : Y.dim = Z.dim := w.spin.dim_image Z
  have leak : k.J.Tiny (Z.leak (P ⊓ Y)) := by
    rw [Sub.leak_inf,inf_eq_left.mpr le,Sub.leak_eq_zero.mpr le,zero_add]
    xrtrop +zetaDelta only [w.spin_fixed h.fixed,delta_formula Y Z]
  have reg := Bank.sky_slope h (P ⊓ Y)
  rw [(delta_formula _ _).1] at reg
  have tiny : k.J.Tiny (z.G.res C * Z.leak (P ⊓ Y)) := by
    xrtrop only [leak,h.small]
  have len := P.dim_inf_add_sup Y
  rw [e] at len
  have eq : (P ⊓ Y).dim = P.dim + Z.dim - (P ⊔ Y).dim := by cash only [len]
  rw [eq] at reg
  have d : k.sky.d Y =ₐ[k.J.v] k.sky.d Z := w.spin_d Z
  change _ ≤ₐ[k.T.v] (k.sky.d (P ⊔ Y) - z.G.res C * (P ⊔ Y).dim).val
  xrtrop (tier := 0) only [tiny,reg,k.sky.super P Y,d]

namespace Lower

def val (k : Setup z) (C a : ℝˢ) (P : k.space.Sub) :=
  k.sky.d P - z.G.res C * (P.dim - (k.ledge a).dim)

@[legal] theorem legal_val : Legal (val k C) := by unfold val; legal

def gain (k : Setup z) (Z) (C x : ℝˢ) :=
  z.G.res C * (k.source x Z).dim - (z.sec x).d (k.source x Z)

def cap (k : Setup z) (Z : k.space.Sub) (C : ℝˢ) :=
  z.G.res C * Z.dim - k.sky.d Z

theorem step (h : k.Regular C Z) {a} (d : k.Duo a x) {P} (p : Z ⊔ k.ledge a ≤ P) :
    ∃ R, Z ⊔ k.ledge (a+x) ≤ R ∧
      (val k C a P + gain k Z C x).val ≤ₐ[k.T.v] val k C (a+x) R := by
  let Q := P ⊔ d.left.spin.image Z
  let U := d.lay.stop ⊤ Q
  let R := d.lay.pass ⊤ Q
  have le : P ≤ R := (show P ≤ Q from le_sup_left).trans le_sup_right
  refine ⟨R,sup_le (le_sup_left.trans (p.trans le)) ?_,?_⟩
  · rw [d.slice]
    exact sup_le (le_sup_right.trans (p.trans le)) (d.lay_top.ge.trans le_sup_left)
  have sub : k.source x Z ≤ U :=
    le_inf le_top (Hom.image_le.mp ((d.lay_source Z).trans le_sup_right))
  have grade := d.bill.grade ⊤ Q
  rw [Bundle.d_top,z.sec_vol] at grade
  have cost := h.source_up d.right sub
  have len := d.lay.dim_stop_pass ⊤ Q
  rw [Sub.dim_top, z.dim_V d.right.width, ← d.right.dim] at len
  rw [show U.dim = (k.ledge x).dim + Q.dim - R.dim by cash only [len]] at cost
  unfold val gain
  rw [d.add_dim]
  xrtrop +zetaDelta (tier := 0) only [grade,cost,h.increase d.left (le_sup_left.trans p)]

theorem pack (h : k.Regular C Z) (s : k.Short x) :
    gain k Z C x ≤ₐ[k.W.v] (k.fraction x * cap k Z C).val := by
  obtain ⟨q,lq,max⟩ := peak
    (fun a P => val k C a (P ⊔ (Z ⊔ k.ledge a))) (by legal)
    (by intros; unfold val; rich)
  let P a := q a ⊔ (Z ⊔ k.ledge a)
  let F a := val k C a (P a)
  have best (a R) (le : Z ⊔ k.ledge a ≤ R) : val k C a R ≤ F a := by
    have t := max a R
    rwa [sup_eq_left.mpr le] at t
  refine s.pack F (fun a d => ?_) (fun a _ => ?_) ?_ lq
  · obtain ⟨R,le,g⟩ := step h d (P := P a) le_sup_right
    xrtrop -triggers +zetaDelta only [g,best _ _ le]
  · have hi : F a ≤ₐ[k.J.v] 0 := by
      unfold F val
      xrtrop only [k.sky_upper (P a), h.nonneg,h.small,
        Sub.dim_mono (show k.ledge a ≤ P a from le_sup_right.trans le_sup_right)]
    have lo := best 0 Z (by rw [k.ledge_zero,sup_bot_eq])
    rw [val,k.ledge_zero,Sub.dim_bot] at lo
    unfold cap
    xrtrop only [hi,lo]
  · unfold cap
    xrtrop only [h.mod_height,k.sky_d Z,h.small,k.dim_space]

end Lower

theorem Short.global (s : k.Short x) (Z) :
    (k.fraction x * k.sky.d Z).val =ₐ[k.W.v]
      x * (k.globalSec.d Z).val / k.len := by
  xrtrop only [fraction_val s.pane (k.sky.d Z),k.sky_d Z,s]

theorem Regular.below (h : k.Regular C Z) (s : k.Short x) :
    x * (k.globalSec.d Z).val / k.len - C * (k.loss x Z).val
    ≤ₐ[k.W.v] (z.sec x).d (k.source x Z) := by
  have p := Lower.pack h s
  unfold Lower.gain Lower.cap at p
  have q : (k.fraction x * k.sky.d Z - z.G.res C * k.loss x Z).val
      ≤ₐ[k.W.v] (z.sec x).d (k.source x Z) := by
    rw [loss_fraction s.pane]
    xrtrop -triggers (tier := 0) only [p]
  xrtrop only [s.global Z,h.small,q,(k.loss x Z).mod]

theorem Short.loss_mod (s : k.Short x) (Z) : k.W.Mod (k.loss x Z) := by
  rw [loss_fraction s.pane]
  xrtrop only [fraction_val s.pane Z.dim,k.dim_space,s,z.dim_V s.pane.width]

theorem Regular.estimate_mod (h : k.Regular C Z) (s : k.Short x) :
    k.W.Mod (x * (k.globalSec.d Z).val / k.len) := by
  xtrop only [h.mod_height,s]

theorem Regular.source_mod (h : k.Regular C Z) (s : k.Short x) :
    k.W.Mod ((z.sec x).d (k.source x Z)) := by
  xrtrop only [h.below s,h.estimate_mod s,h.small,s.loss_mod Z,z.sec_upper (k.source x Z)]

end OAI.NumberTheory.RankCircuits.SQ.Setup

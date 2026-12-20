/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Book.Floor

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Bank

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck} (b : Bank k I)
variable [Soundness]

variable {S : Finset I} {a x : ℝˢ}

omit [Soundness] in
theorem income_bot (M : b.Masks) (c) : b.income (x := x) M c ⊥ = 0 := by
  simp [income,toll,project,Correction.Port.read_bot]

omit [Soundness] in
theorem lay_income (h : b.Apart S) (d : k.Duo a x) {U} (u : z.r.Mod ((z.sec x).d U))
    {P} (p : k.Safe P) (le : P ≤ k.ledge a) :
    (b.income (b.shut S) 0 U + b.pay (b.shut S) 0 P).val ≤ₐ[k.J.v]
    b.pay (b.shut S) 0 (d.lay.pass U P) := by
  suffices (b.income (b.shut S) 0 U + b.pay (b.shut S) 0 P).val ≤ₐ[k.J.v]
      (b.income (b.shut S) 0 (d.lay.stop U P) + b.pay (b.shut S) 0 (d.lay.pass U P)).val by
    rwa [d.lay_stop U le,income_bot,zero_add] at this
  refine grade (n := fun i => k.lensEye (b.s i) x) (m := fun i => k.scope (b.s i)) U P
    h.support h.support le_rfl (fun i hi => ⟨_,
      (k.carries_sky (b.s i) d.left.ready).comp (k.carries_scope _ d.right.width),
      by simp [shut,hi]⟩) d.bill u p

def high (S : Finset I) (C : ℝˢ) (Z P : k.space.Sub) :=
  b.pay (b.shut S) 0 P - b.slope S C * Z.delta P

omit [Soundness] in
@[legal] theorem legal_high (S C) : Legal (b.high S C) := by unfold high; legal

def gain (S : Finset I) (C : ℝˢ) (Z) (U : (z.V x).Sub) :=
  b.income (b.shut S) 0 U + b.slope S C * ((k.source x Z).dim - (k.source x Z).delta U)

def cap (S : Finset I) (C : ℝˢ) (Z) :=
  b.pay (b.shut S) 0 Z + b.slope S C * Z.dim

variable {C : ℝˢ} {Z : k.space.Sub}

omit [Soundness] in
theorem high_bot : b.high S C Z ⊥ = -(b.slope S C * Z.dim) := by rw [high,pay_bot]; simp [Sub.delta_eq]

variable {b}

omit [Soundness] in
theorem high_step (r : k.Regular C Z) (h : b.Apart S) (d : k.Duo a x)
    {U} (u : z.r.Mod ((z.sec x).d U)) {P} (p : k.Safe P) (le : P ≤ k.ledge a) :
    (b.high S C Z P + b.gain S C Z U).val ≤ₐ[k.T.v]
    b.high S C Z (d.lay.pass U P) := by
  have len : (d.lay.pass U P).dim = U.dim + P.dim := by
    have t := d.lay.dim_stop_pass U P
    rwa [d.lay_stop U le,Sub.dim_bot,zero_add] at t
  have cost : Z.delta (d.lay.pass U P) ≤ₐ[k.J.v] (Z.delta P +
      (k.source x Z).delta U - (k.source x Z).dim).val := by
    rw [Z.delta_comm, Z.delta_comm, (k.source x Z).delta_comm,
      (delta_formula _ _).1,len,(delta_formula _ _).1,(delta_formula _ _).1]
    xrtrop -triggers only [d.lay_step U P r.fixed]
  have amt : (b.slope S C * Z.delta (d.lay.pass U P)).val ≤ₐ[k.J.v]
      (b.slope S C * (Z.delta P + (k.source x Z).delta U - (k.source x Z).dim)).val := by
    xrtrop only [cost,b.slope_ok r.nonneg r.small S]
  unfold gain high
  xrtrop (tier := 0) only [amt,b.lay_income h d u p le]

theorem cap_mod (r : k.Regular C Z) (h : b.Apart S) :
    k.f.Mod ((b.cap S C Z).val / k.len) := by
  have lo := pay_slope h.support (b.quiet_shut S) r ⊥
  rw [pay_bot] at lo
  have hi := b.pay_le (b.shut S) 0 Z
  unfold cap
  xrtrop only [lo,hi,k.sky_upper Z,k.dim_space,b.slope_ok r.nonneg r.small S]

omit [Soundness] in
theorem high_safe (r : k.Regular C Z) {P} (le : b.high S C Z ⊥ ≤ b.high S C Z P) :
    k.Safe P := by
  rw [high_bot, high] at le
  xrtrop only [le,b.pay_le (b.shut S) 0 P,k.sky_upper P,k.dim_space,b.slope_ok r.nonneg r.small S]

theorem income_pack (r : k.Regular C Z) (h : b.Apart S) (s : k.Short x)
    {U} (u : z.r.Mod ((z.sec x).d U)) :
    b.gain S C Z U ≤ₐ[k.W.v] (k.fraction x * b.cap S C Z).val := by
  obtain ⟨q,lq,max⟩ := peak
    (fun a Y => b.high S C Z (Y ⊓ k.ledge a)) (by legal)
    (by intros; unfold high; rich)
  let P a := q a ⊓ k.ledge a
  have best (a Y) (le : Y ≤ k.ledge a) : b.high S C Z Y ≤ b.high S C Z (P a) := by
    have t := max a Y
    rwa [inf_eq_left.mpr le] at t
  refine s.pack (fun a => b.high S C Z (P a)) (fun a d => ?_) (fun a _ => ?_)
    (by xtrop only [cap_mod r h]) lq
  · have step := high_step r h d u (high_safe r (best a ⊥ bot_le)) inf_le_right
    xrtrop -triggers only [step,best _ _ (d.lay_bound U (P := P a) inf_le_right)]
  · have start := best 0 ⊥ bot_le
    rw [high_bot] at start
    rw [high,cap]
    xrtrop -triggers only [start,pay_slope h.support (b.quiet_shut S) r (P a)]

theorem income_upper (r : k.Regular C Z) (h : b.Apart S) (s : k.Short x)
    {U} (u : z.r.Mod ((z.sec x).d U)) :
    b.income (b.shut S) 0 U ≤ₐ[k.W.v] (k.fraction x * b.pay (b.shut S) 0 Z +
    b.slope S C * (k.loss x Z + (k.source x Z).delta U)).val := by
  have t := income_pack r h s u
  unfold gain cap at t
  rw [loss_fraction s.pane]
  xrtrop -triggers (tier := 0) only [t]

variable (b) in
include b in
theorem source_ceiling (r : k.Regular C Z) (s : k.Short x)
    (U : (z.V x).Sub) :
    (z.sec x).d U ≤ₐ[k.W.v]
    x * (k.globalSec.d Z).val / k.len + C * ((k.loss x Z).val + (k.source x Z).delta U) := by
  by_cases u : z.r.Mod ((z.sec x).d U)
  · have t := income_upper r b.apart_empty s u
    rw [show b.shut ∅ = ⊤ from funext fun _ => ite_eq_right (Finset.notMem_empty _),
      income_top,pay_top,slope,Finset.sum_empty] at t
    simp only [zero_mul,add_zero] at t
    xrtrop only [t,s.global Z,r.small,s.loss_mod Z,z.dim_V s.pane.width,s]
  · xrtrop only [u,z.sec_upper U,r.nonneg,r.small,r.estimate_mod s,s.loss_mod Z]

end OAI.NumberTheory.RankCircuits.SQ.Setup.Bank

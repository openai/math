/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Defect
public import OAI.NumberTheory.RankCircuits.Por.Table

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


namespace Slope
open Stairs Por Velo MeasureTheory Arena

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V W : C.Obj}
variable (S : Slope V) (c : Car V)

lemma ui : S.flag.unitPt.UI 0 :=
  .of_box (S.box.unitPt (by trop)) (by rtrop)

/-- Slope β vanishes on render. -/
def Silent := ∀ {f}, PL f → c.focus.beta S.flag.unitPt (c.plane.render f) = 0

variable {S c} {f g : Label}

lemma Silent.neutral (b : S.Silent c) {X Y} (a : c.Seen f X) (d : c.Seen g Y) :
    Y.npair S.flag - X.npair S.flag ≺ 1 := by
  have z := d.seen.betaDiff a.seen (c.focus.norm_bdd S.ui)
  rw [b a.pl,b d.pl,sub_self] at z
  trop only [(z.eq HasSt.zero).mp rfl]

lemma Silent.active (b : S.Silent c) :
    c.plane.Active (c.focus.beta S.flag.unitPt) := by
  constructor
  · intro f g p q
    rw [b p, b q, b (p.add q),add_zero]
  · intro f p t
    rw [b p,b (p.scale t),mul_zero]


variable (S c)

structure Tick (r : ℝˢ) (b : Car W) (u : V ⟶ₕ W) : Prop where
  passes : c.Passes b u
  ker : S.tail r = u.ker
  law : b.law = c.law

variable {S c}

lemma Tick.signal {i : index G} {b : Car W} {u : V ⟶ₕ W}
    (h : S.Tick c (frac i) b u)
    {X Y} (a : c.Seen f X) (d : c.Seen g Y) :
    S.signal X i - S.signal Y i ≺ 1 := by
  have t := (h.passes.seen a).ntr (h.passes.seen d)
  rw [h.law] at t
  have k := (a.ntr d).sub t
  rw [sub_self] at k
  rw [S.signal_readout _ i c.volume b.volume h.passes.epi h.ker,
      S.signal_readout _ i c.volume b.volume h.passes.epi h.ker,
      ← mul_sub, sub_sub_sub_comm]
  have m : G.res (frac i) ≼ 1 := by rtrop only [(part i).1,(part i).2]
  trop only [m,(k.eq HasSt.zero).mp rfl]


lemma silent (S : Slope V) (c : Car V)
    (ticks : ∀ r, StairFrac r → 1 ≼ r →
      ∃ (W : C.Obj) (b : Car W) (u : V ⟶ₕ W), S.Tick c r b u) :
    S.Silent c := by
  intro f p
  have q : PL 0 := PL.const _
  obtain ⟨X,a⟩ := c.exists_seen p
  obtain ⟨Y,d⟩ := c.exists_seen q
  have n := S.neutral_of_signal X Y (a.bdd d) fun i h =>
    let ⟨_,_,_,t⟩ := ticks _ (part i) h
    t.signal a d
  rw [S.flag.npair_comm X,S.flag.npair_comm Y] at n
  have m := c.focus.norm_bdd S.ui
  have z := a.seen.betaDiff d.seen m
  rw [show c.plane.render 0 = 0 from c.plane.render_zero,(c.focus.tilt_beta m).zero,sub_zero] at z
  exact z.unique (HasSt.zero.of_approx (by trop only [n]))

end Slope
end OAI.NumberTheory.RankCircuits.Collision

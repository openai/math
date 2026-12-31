module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Brew.Sip
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Potluck

/-! Converting brews to vertical tips. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Brew
open Wall AG Insertion Filter

variable {X B I : Type*} [Fintype B] [LinearOrder I] [OrderTop I] [Fintype I]
  {w : Bean X B I} {f : Flare I}
  {J : Type*} [LinearOrder J] [Fintype J] {Z : Type*}
  (b : Brew Z w f J)
  {R : Roster} {S : Shape R} (D : Till S Z) (i : D.Stage)

def pot : Potluck (D.farm i) (Hot I J) where
  tip d := (b.cup d).tip.map (D.fee i)
  peak := D.fee i b.top

def credit (d) := D.money * b.m.credit d

structure Reads : Prop where
  tip (d) (y : D.Arc i) : ((b.pot D i).tip d).map y.eval =
    ((b.cup d).site (D.look i y)).map (D.money * ·)

variable {b D i}

namespace Reads
variable (h : b.Reads D i)
include h

lemma apex (y : D.Arc i) (d) :
    y.eval ((b.pot D i).tip d).apex = D.money * (b.cup d).apex (D.look i y) :=
  congrArg Tip.apex (h.tip ..)

lemma peak (y : D.Arc i) : y.eval (b.pot D i).peak = D.money * b.top (D.look i y) :=
  h.apex y none

lemma share (y : D.Arc i) (d) :
    (b.pot D i).share y d = D.money * b.profit (D.look i y) d := by
  rw [Potluck.share,h.peak,h.apex,profit,mul_sub]

lemma occurs {y d} (g : (b.pot D i).occurs y d) :
    0 < b.gate (D.look i y) ∧ b.Thin d (D.look i y) := by
  refine active (fun f => g ?_)
  rw [h.tip]
  exact f.also _

end Reads

structure Funds (b : Brew Z w f J) (L : B → D.Horizon)
    (M : Drink I J → D.Horizon) : Prop extends b.WellMade L where
  dom (d) : ∀ᶠ i in D.filter, (M d - b.spared L d) i ∈ (D.farm i).special.gd.weak

namespace Funds
variable {L : B → D.Horizon} {M : Drink I J → D.Horizon} (h : b.Funds L M)
include h

private lemma backed (d : Drink I J) :
    ∀ᶠ i in D.filter,
    (∀ y : D.Arc i, ((b.pot D i).tip d).map y.eval =
      ((b.cup d).site (D.look i y)).map (D.money * ·)) ∧
    (D.farm i).VTip ((b.pot D i).tip d) (b.credit D d) (M d i)
      ((D.money * b.cap) • VDivR.scalar _) := by
  have c := h.toWellMade.coupon (h.dom d)
  have g := h.toWellMade.good
  have p := h.valid.money_pos
  have a := c.apex
  have s := c.shallow g h.valid
  have e := c.deep g h.valid
  filter_upwards [a.paid.fee h.valid,s.paid.fee h.valid,e.paid.fee h.valid,
    a.global h.valid,s.global h.valid,e.global h.valid] with i ha hs he wa ws we
  have read (y : D.Arc i) : ((b.pot D i).tip d).map y.eval =
      ((b.cup d).site (D.look i y)).map (D.money * ·) :=
    congr (congrArg₂ Tip.mk (ha.2 y) (hs.2 y)) (he.2 y)
  have good (y : D.Arc i) : (((b.pot D i).tip d).map y.eval).Good (b.credit D d) := by
    rw [read]
    exact ((b.fair d).site _).change_unit p
  have top (y : D.Arc i) : y.eval ((b.pot D i).tip d).apex ≤
      y.eval ((D.money * b.cap) • VDivR.scalar _) := by
    rw [map_smul,Parameter.Touch.eval_scalar,smul_eq_mul,mul_one]
    exact (ha.2 y).trans_le (mul_le_mul_of_nonneg_left (b.capped ..) p.le)
  refine ⟨read, mul_nonneg p.le (b.fair d).nonneg,good,
    ⟨fun y => ?_, top,wa⟩,
    ⟨fun y => ?_, fun y => (good y).shallow_le.trans (top y),ws⟩,
    ⟨fun y => ?_, fun y => (good y).deep_le.trans (top y),we⟩⟩
  · exact le_of_le_of_eq (mul_nonneg p.le (zero_le_one.trans (b.pays ..))) (ha.2 y).symm
  · exact le_of_le_of_eq (mul_nonneg p.le (b.reserve ..).1) (hs.2 y).symm
  · exact le_of_le_of_eq (mul_nonneg p.le (b.reserve ..).2) (he.2 y).symm

theorem valid_pot :
    ∀ᶠ i in D.filter, b.Reads D i ∧
    (b.pot D i).Valid (fun d => M d i) (b.credit D)
      (D.money * b.cap) (D.money * b.trim) := by
  filter_upwards [eventually_all.mpr h.backed] with i test
  have r : b.Reads D i := ⟨fun _ => (test _).1⟩
  refine ⟨r, fun d => (test d).2, rfl,fun o => ?_,fun s t => ?_⟩
  · rw [r.peak]
    exact mul_le_mul_of_nonneg_left (r.occurs o).2.trim h.valid.money_pos.le
  · exact (r.occurs s).2.single (r.occurs t).2

end Funds
end OAI.NumberTheory.Langlands.LatticeModifications.Point.Brew

module

public import OAI.NumberTheory.ShaFiniteness.Tape.LossAPI
public import OAI.NumberTheory.ShaFiniteness.Ops.HN

/-!
# HN price of a tape history

Assemble the HN cuts into a flag and apply the cut support theorem.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Tape
open OAI.NumberTheory.HeckeWeil.AR

variable [FlagTheory.{1}] {D : Script} {S : Square D} (t : Tape S)

def price (B : t.Hist) : F t.Cut :=
  assemble (F t.Cut) fun s => t.hn B (-s)

variable [t.Valid]

lemma atPrice (B : t.Hist) : (t.delay B).AtPrice (t.price B) :=
  (t.delay_good B).atPrice (t.deg_bot B) (t.opt_bot B) (t.opt_top B)

lemma cut_price (B s) : cut (t.price B) s = t.hn B (-s) :=
  (t.atPrice B).cut_eq s

lemma deg_le_pair (B) {X} (h : t.Small X) :
    t.deg B X ≤ pair (t.price B) (indic X) :=
  (t.atPrice B).support h

lemma deg_eq_pair {B s X} (h : t.Opt B s X) :
    t.deg B X = pair (t.price B) (indic X) :=
  (t.atPrice B).eq_pair h

lemma len_price (B) : len (t.price B) = t.deg B ⊤ :=
  (t.atPrice B).deg_top.symm

lemma anchor_le_price (B : t.Hist) : anchor (-B.cost) ≤ t.price B := by
  rw [anchor_le_iff, cut_price, neg_neg]
  exact t.hn_top le_rfl

lemma price_nonpos (B) : t.price B ≤ 0 := by
  rw [← anchor_zero, le_anchor_iff]
  intro s hs
  rw [cut_price, t.hn_bot B (neg_neg_of_pos hs)]

@[simp]
lemma price_nil : t.price [] = 0 :=
  (t.price_nonpos []).antisymm (by simpa using t.anchor_le_price [])

end OAI.NumberTheory.ShaFiniteness.Tape

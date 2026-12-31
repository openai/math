module

import Mathlib.Tactic.Positivity
public import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Gift
public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesInvoice

/-!
# Delivery from one powered bank
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hum
open Filter Mirror
open scoped Ac ENNReal

open Crystal

def vol (d : ℕ) (b : ℝ) : ℝ := b ^ d / d.factorial

/-- Explicit tolerance from Crystal tolerance; `T.ε ≤ e / 4`. -/
def allowance (d : ℕ) (T : Tolerance) (e : ℝ) : ℝ :=
  min T.δ (e / 4) * (min (e / (8 * d)) (1 / 2)) ^ d / ↑(max 4 ⌈12 / e⌉₊) / 2

lemma allowance_pos {d : ℕ} (hd : 0 < d) (T : Tolerance) {e : ℝ} (he : 0 < e) :
    0 < allowance d T e := by
  have := T.δ_pos
  unfold allowance
  positivity

/-- Scales of a delivery. -/
structure Order (d : ℕ) where
  pos : 0 < d
  e : ℝ
  T : Tolerance
  small : T.ε ≤ e / 4
  L : ℝ
  h : ℝ
  u : ℝ
  b : ℝ
  C : ℝ
  width : 0 < h
  unit : 0 ≤ u
  b_pos : 0 < b
  b_le : b ≤ C
  room : C + b ≤ L


namespace Order
variable {d : ℕ} (o : Order d)

def thresh : ℝ := allowance d o.T o.e * o.h * (o.u * vol d o.b)
def loss : ℝ := o.e * o.h * (o.u * vol d o.C)

lemma L_pos : 0 < o.L :=
  (add_pos (o.b_pos.trans_le o.b_le) o.b_pos).trans_le o.room

end Order

variable {I : Type} {g : I → Gear} (U : UFrame I)

section bill
variable {d : ℕ} (o : Order d) {X : Wire g}

/-- Bill one (possibly powered) limb. -/
structure Bill (x : Sleeve X) where
  cat : Ac.{0}
  [abel : Abel cat]
  [measured : EMeasured cat]
  wire : cat
  pack : cat
  a : Shutter pack
  b : Shutter wire
  v : Voice U x.m X wire
  jet : JetFlag a d
  density : jet.u = o.u
  invoice : Invoice jet b o.L

attribute [instance] Bill.abel Bill.measured


namespace Bill
variable {U o} {x : Sleeve X} (b : Bill U o x)

/-- Posted jet-region. -/
abbrev paid (p : ℝ) : Snapshot b.b := b.invoice.post (b.jet.cup o.L o.h p)

abbrev width (hu : 0 < o.u) : JetWidth d o.L o.h (b.jet.Tray o.L o.h) :=
  b.jet.width o.pos (b.density.symm ▸ hu) o.L_pos o.width

/-- Input coverage (up to haze). -/
structure Detects (haze : ℝ≥0∞) : Prop where
  cap : b.invoice.floor.val ≤ b.v.stamp x.cap
  cover : (elen b.cat).eGap (b.v.stamp x.base) (b.paid o.C).val ≤ haze

/-- Output receives. -/
def Charges : Prop := (b.paid o.C).val ≤ b.v.stamp x.base

/-- Parameter clearance through low-jets. -/
structure Crown (θ : ℝ) : Prop where
  cap : b.v.stamp x.cap = b.invoice.floor.val
  low : x.base = ⊥ ∨ (b.paid o.b).val ≤ b.v.stamp x.base
  full : o.h * (o.u * vol d o.b) - gap (b.paid o.b) b.invoice.floor + θ ≤ o.thresh


variable {Y Z : Wire g} {y : Sleeve Y} {z : Sleeve Z}

/-- Pair two inputs on a bill. -/
structure Pairing (f : Pair X Y Z)
    (a : Bill U o x) (b : Bill U o y) (c : Bill U o z) where
  fieldSplit : SnapSplit a.b b.b c.b
  depot : SnapSplit a.a b.a c.a
  sends : a.v.Sends b.v c.v f fieldSplit.ram
  floors : fieldSplit.Sees a.invoice.floor b.invoice.floor c.invoice.floor
  jets : depot.Jets a.jet b.jet c.jet
  together : Invoice.Together depot fieldSplit a.invoice b.invoice c.invoice


abbrev Pairing.ram {a : Bill U o x} {b : Bill U o y} {c : Bill U o z}
    {f : Pair X Y Z} (p : Pairing f a b c) :=
  p.jets.tray o.L_pos o.width.le

end Bill
end bill

variable {J : Type} [Fintype J] (ι : Type) [Fintype ι] (o : Order (Fintype.card ι))

/-- Delivering to `GiftCore` for one powered bank, in either solo or batch mode. -/
structure Delivery {X Y : J → Wire g} {Z : Wire g}
    (f : ∀ j, Pair (X j) (Y j) Z)
    (x : ∀ j, Sleeve (X j)) (y : ∀ j, Sleeve (Y j)) (z : Sleeve Z)
    (haze : ℝ≥0∞) (θ : ℝ) where
  input : ∀ j, Bill U o (x j)
  param : ∀ j, Bill U o (y j)
  dest : Bill U o z
  pair : ∀ j, Bill.Pairing (f j) (input j) (param j) dest
  detects : ∀ j, (input j).Detects haze
  crown : ∀ j, (param j).Crown θ
  charges : dest.Charges
  clear (hu : 0 < o.u) :
    Fintype.card J = 1 ∧ DensityCriterion ι o.T
      (fun j => (input j).width hu) (fun j => (param j).width hu)
      (dest.width hu) (fun j => (pair j).ram)
    ∨ o.T.N ≤ Fintype.card J ∧ DensityCriterion ι o.T
      (fun j => (param j).width hu) (fun j => (input j).width hu)
      (dest.width hu) (fun j => (pair j).ram.swap)


/-- Closure dependency: universal shift. -/
structure GiftAPI : Prop where
  gives {I J ι : Type} [Fintype J] [Nonempty J] [Fintype ι]
    {g : I → Gear} {U : UFrame I} {X Y : J → Wire g} {Z : Wire g}
    {f : ∀ j, Pair (X j) (Y j) Z} {x : ∀ j, Sleeve (X j)} {y : ∀ j, Sleeve (Y j)}
    {z : Sleeve Z} {o : Order (Fintype.card ι)} {haze : ℝ≥0∞} {θ : ℝ} :
    0 ≤ θ → Delivery U ι o f x y z haze θ →
      GiftCore U f x y z (.ofReal θ) (haze + ENNReal.ofReal o.loss)


end OAI.NumberTheory.Langlands.LatticeModifications.Hum

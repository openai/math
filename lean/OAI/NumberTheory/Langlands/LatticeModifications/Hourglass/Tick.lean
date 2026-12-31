module

public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Canvas
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Value
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Balanced.Balance
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lighting

/-!
# Hourglass: yearwise paid-context interface

Compare two evaluations by paid context. In a tick, each can be
compared (above it in a wide cell) to an ensemble of bead evaluations,
the **same** ensemble for the two. This interface is before going into
the linear algebra; it isolates all necessary fees in cell language.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

open Filter Supply PIT Dust

set_option autoImplicit false

variable {I : Type}

structure Tick (M : Machine I) (i : I) where
  S : Easel.Scheme
  d : Draft
  K : Tokens
  B : Badges
  w : Weave (M.N i) Badge
  /-- Eligible term words of problem. -/
  dom : Tokens → Prop
  /-- Target rank (before payment; but normalized by rate). -/
  target : Tokens → ℝ
  /-- Context: false = bare; true = marked. -/
  ctx : Bool → Tokens
  rate : Bool → ℝ
  n : ℕ
  rx : Fin n → ℝ
  wide : Bool → Tokens → Cell Badge
  bead : Fin n → Tokens → Cell Badge
  push : Bool → Cell Badge
  pull : Bool → Fin n → Cell Badge

variable {M : Machine I} {i : I}

namespace Tick

variable (t : Tick M i)

def copies (a : Bool) (j : Fin t.n) : ℕ :=
  ⌊t.rate a / (t.n * t.rx j)⌋₊

abbrev cell : Tokens → Cell Badge := t.S.cell t.d

abbrev start (a : Bool) (P : Tokens) := t.cell (t.ctx a ∪ P)

/-- Along a problem increment. -/
structure Continues (P D Q : Tokens) : Prop where
  start (a) : Join (t.start a P) (t.cell D) (t.start a Q)
  wide (a) : Join (t.wide a P) (t.cell D) (t.wide a Q)
  bead (j) : Join (t.bead j P) (t.cell D) (t.bead j Q)

structure Says (P : Tokens) : Prop where
  disjoint (a) : Disjoint (t.ctx a) P
  sub (a) : t.ctx a ∪ P ⊆ t.K
  fits (a) : (t.wide a P).Fits t.B
  push (a) : Join (t.start a P) (t.push a) (t.wide a P)
  pull (a j) : Join (t.bead j P) (t.pull a j) (t.wide a P)

structure Good (ℓ : Lamp (M.bench i)) : Prop where
  lamp : ℓ.Balanced
  supply : Spigot.Supply (M.bench i).rank
  valid : t.w.Valid t.B
  agrees : Book.Agrees t.K (M.R i).book (t.S.book t.d t.w)
  support : (M.R i).On t.K
  speech {P} : t.dom P → t.Says P
  continues {P D Q} : t.dom P → t.dom Q → CatWords P D Q → t.Continues P D Q
  pos : 0 < t.n
  rate_pos (a) : 0 < t.rate a
  rx_pos (j) : 0 < t.rx j

def Near (P : Tokens) (ε : ℝ) (X : Cell Badge) (r : ℝ) :=
  |(M.bench i).rank (t.w.v X) / r - t.target P| ≤ ε

structure Fee (ℓ : Lamp (M.bench i)) (P : Tokens) (ε : ℝ) : Prop where
  start (a) : t.Near P ε (t.start a P) (t.rate a)
  wide (a) : t.Near P ε (t.wide a P) (t.rate a)
  bead (j) : t.Near P ε (t.bead j P) (t.rx j)
  push (a) : Insert.Single ℓ.cost (t.w.mult (t.start a P) (t.push a) (t.wide a P)) none
    (ε * t.rate a)
  pull (a) : Insert.Row ℓ.cost (fun j => t.w.mult (t.bead j P) (t.pull a j) (t.wide a P))
    (t.copies a) none (ε * t.rate a)

structure Valid (ℓ : Lamp (M.bench i)) (cap ε : ℝ) : Prop extends t.Good ℓ where
  fee {P} : t.dom P → t.Fee ℓ P ε
  bound {P} : t.dom P → |t.target P| ≤ cap
  ratio (a) : ∑ j, t.rx j ≤ ε * t.rate a

structure Fits (p : Pkt (M.N i) Grade) : Prop where
  dom (j) : t.dom (word (p.term j))
  deg (j) : deg (word (p.term j)) = (p.term j).g

/-- A one-word paid context. -/
structure Paid (a : Bool) (q : Pkt (M.N i) Grade) (ε : ℝ) : Prop where
  unique : Nonempty (Unique q.idx)
  deg (j) : deg (t.ctx a) = (q.term j).g
  norm (j) : |(M.bench i).rank (q.term j).aux * t.rate a - 1| ≤ ε

end Tick

def Winds (U : UFrame I) (v : Viewer M)
    {ι : Type} (P : ι → Batch M.N) (q : Bool → Batch M.N) : Prop :=
  ∃ cap, 1 ≤ cap ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f,
    ∃ t : Tick M i, t.Valid (v.lamp i) cap ε ∧
      (∀ j, t.Fits (P j i) ∧ weight M (P j) i ≤ cap) ∧
      ∀ a, t.Paid a (q a i) ε

def wt (M : Machine I) (i : I) (p : Pkt (M.N i) Grade) : ℝ :=
  ∑ j, (M.bench i).rank (p.term j).aux

structure Tick.Sweeps (t : Tick M i) (ℓ : Lamp (M.bench i)) (cap ε : ℝ)
    (q : Bool → Pkt (M.N i) Grade) : Prop where
  bound (a) {p} : t.Fits p →
    (M.bench i).rank (M.wire i ((q a).mul p)) ≤ 2 * (cap+1) * wt M i p
  diff {p r} (f : Mat (M.R i) (M.bench i).A p r) : t.Fits p → t.Fits r →
    |ℓ.eye.cost (M.fire i (f.wl (q false))) - ℓ.eye.cost (M.fire i (f.wl (q true)))| ≤
      100 * ε * (cap+1) * (wt M i p + wt M i r)

/-- The annual comparison. -/
class Sweep : Prop where
  ok {I : Type} {M : Machine I} {i : I} {t : Tick M i} {ℓ cap ε q} :
    1 ≤ cap → 0 < ε → ε ≤ 1 → t.Valid ℓ cap ε → (∀ a, t.Paid a (q a) ε) →
    t.Sweeps ℓ cap ε q

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

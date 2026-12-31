module

public import OAI.MeasureTheory.Langlands.MapOrZero
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt
public import OAI.NumberTheory.Langlands.Base.Compact
public import OAI.NumberTheory.Langlands.PointEval
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointRestrict

/-!
# Windows on compact orbits

Functions of fc:orb:windows. See `OrbitsCompactAPI` (`HaveCompact`) for statements.
Some definitions totalized; intended for valid towers.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open MeasureTheory.Langlands

open _root_.MeasureTheory
open scoped ENNReal

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

/-- Point of an ambient evaluation. -/
@[expose] def tangent (L : T.Level) {w : B.R.Place} (e : w.Eval) : Point L.H :=
  e.point.restrict (L.horiz false).realize.toMap

/-- Evaluation at a compact place gives a point on a compact orbit. -/
def compactPt (L : T.Level) [Nonempty L.CompactPt] (v : Option Nat.Primes)
    (e : (B.compact v).Eval) : L.CompactPt :=
  Classical.epsilon fun x => x.point = L.tangent e

theorem compactPt_spec [Nonempty L.CompactPt] {v : Option Nat.Primes}
    {e : (B.compact v).Eval} (h : ∃ x : L.CompactPt, x.point = L.tangent e) :
    (L.compactPt v e).point = L.tangent e := Classical.epsilon_spec h

/-- Probability law on a compact orbit. -/
def compactLaw (L : T.Level) (v : Option Nat.Primes) : Measure L.CompactPt :=
  open Classical in
  if _ : Nonempty L.CompactPt then mapOrZero (L.compactPt v) (B.compact v).law else 0

theorem compactLaw_eq (L : T.Level) [h : Nonempty L.CompactPt] (v : Option Nat.Primes) :
    L.compactLaw v = mapOrZero (L.compactPt v) (B.compact v).law := by
  rw [compactLaw, dite_eq_left h]

namespace CompactPt

/-- Rational place. -/
def label (x : L.CompactPt) : Option Nat.Primes :=
  Classical.epsilon fun v => ∃ e : (B.compact v).Eval, L.tangent e = x.point

/-- A choice of representation (not claimed measurable). -/
def eval (x : L.CompactPt) : (B.compact x.label).Eval :=
  Classical.epsilon fun e => L.tangent e = x.point

theorem eval_spec {x : L.CompactPt}
    (h : ∃ v, ∃ e : (B.compact v).Eval, L.tangent e = x.point) :
    L.tangent x.eval = x.point :=
  Classical.epsilon_spec (Classical.epsilon_spec h)

@[expose] section

def trace (x : L.CompactPt) (X : L.H.C) (t : ℝ) : ℝ :=
  x.eval.trace ((L.horiz false).realize.c X) t

def slope (x : L.CompactPt) (X : L.H.C) (t : ℝ) : ℝ :=
  x.eval.slope ((L.horiz false).realize.c X) t

def loss (x : L.CompactPt) (X : L.H.C) : ℝ≥0∞ :=
  x.eval.loss ((L.horiz false).realize.c X)

def Done (x : L.CompactPt) (X : L.H.C) (t : ℝ) : Prop :=
  x.eval.Done ((L.horiz false).realize.c X) t

end
end CompactPt
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

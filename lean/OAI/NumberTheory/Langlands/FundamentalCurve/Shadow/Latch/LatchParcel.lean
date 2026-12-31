module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Compact
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LWire

/-!
# Parcels

Quotients of bundles measured on layers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch
open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}

variable (L : T.Level)

/-- Profile across all layers, perfect through the lower function,
zero at or past the upper. -/
structure Band (m : ℝ) (D : L.H.C) (a b : L.CompactPt → ℝ) : Prop where
  lower (x : L.CompactPt) {t} : 0 ≤ t → t < a x → x.slope D t = m
  upper (x : L.CompactPt) {t} : 0 ≤ t → b x ≤ t → x.slope D t = 0
  wander (p : L.Pt) : ¬ IsCompact (MulAction.orbit L.Z p) → p.toPoint D = 0

def FromOn {R : Arith} (V : R.Bundle) (D : R.C) : Prop :=
  ∃ q : Mor V.obj D, q.Epic

def Parcel (a b : L.CompactPt → ℝ) : Prop :=
  ∃ V D, FromOn V D ∧ 0 < V.rank ∧ IsTorsion D ∧ Band L V.rank D a b

def Box (m : ℝ) (D : L.H.C) : Prop :=
  ∃ X : B.R.N, len B.R.N X = m ∧ FromOn (L.wire X) D

abbrev r (B : Base) : B.R.N → ℝ := len B.R.N

abbrev i : Map L.H B.R := (L.horiz false).realize.toMap

abbrev j : TFun B.R.N L.H.C :=
  (L.horiz false).F.seq L.H.objT

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch


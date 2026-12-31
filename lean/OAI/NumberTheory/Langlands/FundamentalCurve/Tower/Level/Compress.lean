module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.BundleStrict
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LWire
public import OAI.NumberTheory.Langlands.FundamentalCurve.Corner
public import OAI.NumberTheory.Langlands.TensorSb

/-! # Strict compression statement -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable (L : T.Level) {X Y Z : B.R.NG}

/-- Strict wire map. -/
def WireStrict (f : Mor X Y) : Prop :=
  ∃ g, (L.wire X).Strict (L.wire Y) g ∧ L.liftArrow g = f

/-- Rational horizontal cut on a wire. -/
def WireCut (p : (B.R.ofNG X).Cut) : Prop :=
  (B.R.ofNG X).Rational p ∧ L.D.sub.mem (X := X) p

/-- Diagonal split of cut using strict corners. -/
structure WireSplit (p : (B.R.ofNG X).Cut) (c : Corner X Y) (d : Corner X Z) : Prop where
  total : c.e + d.e = aid X
  valid : c.Valid (fun _ _ => L.WireStrict)
  valid' : d.Valid (fun _ _ => L.WireStrict)
  range_eq : (B.R.ng.map c.i).range = p

/-- Split after amplification with S. -/
def CanSplit (p : (B.R.ofNG X).Cut) (Y Z S : B.R.NG) : Prop :=
  ∃ (c : Corner (X ⊗ₒ S) (Y ⊗ₒ S)) (d : Corner (X ⊗ₒ S) (Z ⊗ₒ S)),
    L.WireSplit (p.tensor ⊤) c d

/-- A bundle is strictly isomorphic to a wire after amplification. -/
def FitsWire (A : L.H.Bundle) (X S : B.R.NG) : Prop :=
  ∃ e, (A.tensor (L.wire S)).StrictIso (L.wire (X ⊗ₒ S)) e

/-- fc:stack:compression forms. -/
structure Compress : Prop where
  fit (A : L.H.Bundle) (X : B.R.NG)
    (hrank : A.rank = (B.R.ofNG X).rank) :
    ∃ S, (B.R.ofNG S).rank = 1 ∧ L.FitsWire A X S
  split {ι : Type} [Countable ι] (X Y Z : ι → B.R.NG)
    (p : ∀ i, (B.R.ofNG (X i)).Cut)
    (hp : ∀ i, L.WireCut (p i))
    (hr : ∀ i, B.R.rank (p i).obj = (B.R.ofNG (Y i)).rank)
    (hr' : ∀ i, (B.R.ofNG (X i)).rank =
      (B.R.ofNG (Y i)).rank + (B.R.ofNG (Z i)).rank) :
    ∃ S, (B.R.ofNG S).rank = 1 ∧ ∀ i, L.CanSplit (p i) (Y i) (Z i) S

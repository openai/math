module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Trials
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hem.Prices
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hem.Stops

/-! Endpoint law for trials on one axis. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hem

open ArithmeticIntersections Arith Strand
open scoped ENNReal unitInterval

/-- Boundary of the normalized length calculation; last argument is
the point to evaluate at. -/
inductive Boundary {R : Arith} : Point R → ℝ≥0∞ → Point R → Prop where
  | short (x) : Boundary x 0 x
  | long (x) : Boundary x ∞ (Point.generic R)
  | generic (d) : Boundary (Point.generic R) d (Point.generic R)

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
  {C : Ac.{0}} {V : C → Type} {J : Type} {X : C}

structure Reply (D : Venue L) (F : AF C L.H.B) (t : PPTrial V J X) where
  curve : (Point L.H × ℝ≥0∞) × (Inputs F V × (J → I)) → ℝ
  continuous : Continuous curve
  length (x : L.Pt) (d : ℝ) (hd : 0 < d) (y μ) :
    curve ((x.toPoint, .ofReal d), y, μ) =
      D.trialLen x d F t (fun i => y _ i) (fun j => d * (μ j : ℝ)) / d
  fee : Point L.H → Inputs F V → (J → Bool) → ℝ
  prices : Prices F t fee
  boundary {x d z} (h : Boundary x d z) (y μ) (s : Stops) (fit : s.Fits μ) :
    curve ((x, d), y, μ) = s.total μ (fee z y)

end OAI.NumberTheory.Langlands.FundamentalCurve.Hem

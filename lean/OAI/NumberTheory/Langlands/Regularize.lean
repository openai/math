module

public import OAI.NumberTheory.Langlands.CutObs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutMobile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space

/-!
# Softening heights and bids
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open scoped ENNReal

/-- Constant predicate with a constant complement in a finite coordinate axis. -/
structure _root_.OAI.NumberTheory.Langlands.RawPP.Height.Split {S : PP Mat} (h : S.Height) (X : Cut S) : Prop where
  flat : h.Flat X
  compl : ∃ K Y, h.Flat Y ∧ X ⊔ Y = Cut.axis K ∧ Disjoint X Y

def _root_.OAI.NumberTheory.Langlands.RawPP.Height.SplitI {S : PP Mat} (h : S.Height) (I : Ivl S) : Prop :=
  h.Split I.lo ∧ h.Split I.hi

namespace Space.Gauge

variable {S : Space} (h : S.Gauge)

/-- Cost of W with two gap penalties against target X. -/
def penalty (a b : ℝ) (X W : Cut S) : ℝ≥0∞ :=
  h.cut W + ENNReal.ofReal (a * W.gap X + b * X.gap W)

/-- Softened height (used for a, b ≥ 0). -/
def soft (a b : ℝ) (X : Cut S) : ℝ :=
  (⨅ W, h.penalty a b X W).toReal

/-- Height plus d times rank. -/
def bill (d : ℝ) (W : Cut S) : ℝ≥0∞ :=
  h.cut W + ENNReal.ofReal (d * W.rk)

/-- Minimum bill of a cover (used for d ≥ 0). -/
def bid (d : ℝ) (X : Cut S) : ℝ :=
  (⨅ W, ⨅ (_ : X ≤ W), h.bill d W).toReal

end Space.Gauge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

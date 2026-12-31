module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Rect
public import OAI.NumberTheory.Langlands.PortAPI

/-!
# Rectangle API

Paper II `fc:O8:rectangle` and `fc:contact:eq3`. Lifted convention:
the jet itself is already a cut in the product of the ambient bundles.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Jet TopologicalSpace

class RectangleTheory : Prop where
  «first» {R : Arith} [Ambient R] {G : Type} [Group G] [TopologicalSpace G]
      [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
      [T2Space G] [SecondCountableTopology G]
      {P : PrimePlaces R} {s : Sample P G}
      {L M : ℝ} {a : Tape P L} {b : Tape P M} {l : a.Label G} {k : b.Label G}
      (hl : Setup l s) (hk : Setup k s)
      {p : Port L} {w v : ℝ} {H X A E : Profile G}
      (hw : p.Fits w (H + X)) (hv : 0 ≤ v) (h : FirstRect X A E) :
    jet l s p w (H + X) (b.T v) (k.kernel v A) ⊓ p.D l w H (b.T v) ≤
      (tRight (p.S a w).gen).sub (k.kernel v E) ⊔ p.D l w (H + X) (b.T v)
  second {R : Arith} [Ambient R] {G : Type} [Group G] [TopologicalSpace G]
      [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
      [T2Space G] [SecondCountableTopology G]
      {P : PrimePlaces R} {s : Sample P G}
      {L M : ℝ} {a : Tape P L} {b : Tape P M} {l : a.Label G} {k : b.Label G}
      (hl : Setup l s) (hk : Setup k s)
      {p : Port L} {w v : ℝ} {H X A E : Profile G}
      (hw : p.Fits w (H + X)) (hv : 0 ≤ v) (h : SecondRect X A E) :
    (tRight (p.S a w).gen).sub (k.kernel v E) ⊓ p.D l w H (b.T v) ≤
      jet l s p w (H + X) (b.T v) (k.kernel v A)

end OAI.NumberTheory.Langlands.FundamentalCurve

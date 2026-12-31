module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactHave
public import OAI.NumberTheory.Langlands.FundamentalCurve.Length
public import OAI.NumberTheory.Langlands.Speaks

/-!
# Contact guard after a common prior

Arithmetic API target.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

variable {R : Arith} {P : PrimePlaces R} {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  {r} {t : Tape P r} (l : t.Label G) (w : ℝ)

def guardCost (H A E : Profile G) : R.C :=
  let k := fun F => (t.T w).sat (l.kernel w F)
  ((k (H+A) ⊔ k (H+E)).proj.push (k H)).obj

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Tower.Level Contact

namespace Tower.Level

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)
  [SecondCountableTopology L.K] [L.CompactLaws]

/-- Loss identity, zero residual, stabilization by caps. -/
structure GuardSafe (m : ℝ) (A E : Profile L.K) (X : B.R.C) : Prop where
  torsion : IsTorsion X
  residual : residual B.compact X = 0
  loss (v) (e : (B.compact v).Eval) :
    e.loss X = ENNReal.ofReal m * (A.crossing E).fee (L.contact (L.compactPt v e))
  done (v) (e : (B.compact v).Eval) {U}
    (hc : Caps A E U) {d} (h0 : 0 ≤ d)
    (hu : U.fee (L.contact (L.compactPt v e)) ≤ ENNReal.ofReal d) :
    e.Done X d

end Tower.Level

/-- Guard through prior on a Lie level. -/
class HaveContactGuard : Prop extends HaveLevelContact where
  guard {B : Base} [B.Valid] {T : Tower B} [T.Valid] {q : LieQuotient T.K}
      {r} {t : Tape B.P r} {l : t.Label (lie q).K} (hl : (lie q).IsTape l)
      {w H A E} (hb : l.BraidOK w H A E) :
    (lie q).GuardSafe t.mult A E (l.guardCost w H A E) ∧
    (lie q).GuardSafe t.mult A E (l.slots.braid w H A E).range.quot

namespace Tower.Level.IsTape
export HaveContactGuard (guard)
end Tower.Level.IsTape

end OAI.NumberTheory.Langlands.FundamentalCurve

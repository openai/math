module

public import OAI.NumberTheory.Langlands.FundamentalCurve.SimultaneousScope
public import OAI.NumberTheory.Langlands.FundamentalCurve.Restored
public import OAI.MeasureTheory.Langlands.ThinBoundaries

/-!
# Bounds and restoration for the simultaneous marking
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open MeasureTheory.Langlands

open scoped Ac

open ArithmeticIntersections Arith Tower

variable {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : ℝ} {t : Tape B.P L}

/-- The remaining conclusions in `axes:atlas`. Also packages
`axes:slot` and `axes:pullback`. -/
structure AtlasAxes : Prop extends SimultaneousScope, HaveRestoration where
  cells {B : Base} [B.Valid] {T : Tower B} [T.Valid] (q : LieQuotient T.K)
      (D γ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {L : ℝ} {t : Tape B.P L} {l : t.Label T.K} (_ : T.Simultaneous l)
      (b : Box L) (_ : b.band.len ≤ 1) {s} (hs : ThinBoundary s D γ),
      let y := l.post q.proj
      let f := b.bar hs.measurableSet
      y.Regular f ∧ ∀ w, y.qdeg b w f ≤
        b.moment * (w * (haarProb q.G).real s + C * b.age * Real.log (2 / b.band.len))

theorem Tower.Simultaneous.restored [HaveRestoration] {l : t.Label T.K}
    (h : T.Simultaneous l) (q : LieQuotient T.K) :
    (l.post q.proj).Phase (T.restored q) :=
  T.restored_phase _ (h.phase q) h.full h.uses

end OAI.NumberTheory.Langlands.FundamentalCurve

module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Clear
public import OAI.NumberTheory.Langlands.LevelStage
public import OAI.NumberTheory.Langlands.PointSpectrum
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.IsTape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EvalOverlap

/-!
# Tape kernels at tangent points
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)
  {r : ℝ} {t : Tape B.P r} (x : L.Pt) (l : t.Label L.K)

/-- Tangent specialization of a tape kernel. -/
def tanKernel (w : ℝ) (A : Profile L.K) : (t.T w).Cut :=
  open Classical in
  if h : (t.T w).Neutral then
    (L.stage false).wsp x.toPoint (X := ⟨_,h⟩) (l.kernel w A)
  else ⊥

theorem tanKernel_eq_wsp (w : ℝ) (A : Profile L.K) (h : (t.T w).Neutral) :
    L.tanKernel x l w A =
    (L.stage false).wsp x.toPoint (X := ⟨_,h⟩) (l.kernel w A) :=
  dite_eq_left h

/-- Tangent overlap. -/
def tanOverlap (w : ℝ) (A E : Profile L.K) : ℝ :=
  (t.T w).rank - rk (L.tanKernel x l w A ⊔ L.tanKernel x l w E)

/-- Overlap with a tangent (second profile). -/
def mixedOverlap {v : B.R.Place} (e : v.Eval) (w d : ℝ) (A E : Profile L.K) : ℝ :=
  e.overlap v.canSpec d (t.T w) (l.kernel w A) (L.tanKernel x l w E)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

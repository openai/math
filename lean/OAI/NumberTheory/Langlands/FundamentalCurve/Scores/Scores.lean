module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MeterBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowScores

/-! # Meters on scored operator algebras -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Scores

variable (k : Type) [Field k]
variable {G : Ground} {A : Arena G} {L : Type} [Ring L] [Algebra k L]

/-- Use the height score as a meter. -/
def meter (s : Scores A L) : Meter k L where
  rat := s.rat
  height := s.height

end OAI.NumberTheory.Langlands.FundamentalCurve.Scores

module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtlasAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.RunSetup.Setup
public import OAI.NumberTheory.Langlands.FormComplete
import OAI.NumberTheory.Langlands.Base.Coherent

/-! A run setup at each Lie stage with all primes. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas
open ArithmeticIntersections

theorem runSetup [BaseFormCompleteAPI] {B : Base} [B.Valid] {T : Tower B}
    (A : T.Atlas) [A.Valid] [A.Unit] (q : LieQuotient T.K) :
    (A.proj (.lie q)).RunSetup (G := q.G) (T.motion q) :=
  ⟨⟨A.phase q, A.full, A.mult⟩, inferInstance, inferInstance, B.formComplete⟩

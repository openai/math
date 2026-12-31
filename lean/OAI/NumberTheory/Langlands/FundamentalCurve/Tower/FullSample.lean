module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LevelLevel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeSample

/-!
# A horizon sample all the way up the tower
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open Filter
variable {B : Base} {T : Tower B}

/-- A single sample satisfying the horizon law and compatible at all
return germs with the samples of Lie stages. -/
structure Approximates (T : Tower B) (s : Sample B.P T.K) : Prop where
  horizon : s.IsHorizon 1
  selected (γ : ReturnGerm B.P) : γ.Selected s
  theta (γ : ReturnGerm B.P) (q : LieQuotient T.K) :
    TimeGroup.map q.proj (γ.theta s) = γ.theta (T.motion q).sample

open Classical in
/-- A sample for the full group; no continuity in evaluations is needed.
Its displacement at each return germ will project to that at each Lie stage. -/
def sample (T : Tower B) : Sample B.P T.K :=
  if h : ∃ s, T.Approximates s then h.choose else
    { h := fun _ _ => 1, sel := fun _ => Set.univ }

theorem approximates_of_exists (T : Tower B) (h : ∃ s, T.Approximates s) :
    T.Approximates T.sample := by
  rw [sample, dite_eq_left h]
  exact h.choose_spec

/-- A sample at the given level. -/
@[instance_reducible] def Level.sample : (L : T.Level) → Sample B.P L.K
  | .lie q => (T.motion q).sample
  | .full => T.sample

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower

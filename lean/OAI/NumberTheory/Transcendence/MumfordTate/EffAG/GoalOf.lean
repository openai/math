module

/-! A utility for writing the proofs of API classes. -/

namespace OAI.NumberTheory.Transcendence.Effective

/-- The target of proving an API field. Write e.g. `GoalOf @API.someField`. -/
public abbrev GoalOf {A P : Prop} (_ : A → P) : Prop := P

end OAI.NumberTheory.Transcendence.Effective

module

public import OAI.NumberTheory.Transcendence.Eff.Data

/-! A convenient combined task for a finite type. -/

namespace OAI.NumberTheory.Transcendence.Effective

@[expose] public noncomputable def finData (α : Type*) [ERep α] : ETask := decEqE α ∧ₑ listAll α

end OAI.NumberTheory.Transcendence.Effective

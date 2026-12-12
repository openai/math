module

public import OAI.NumberTheory.Transcendence.Deep.Frob.Conclusion
public import OAI.NumberTheory.Transcendence.Deep.Frob.Special

/-! Slightly enhanced node with multiplicativity. -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Deep.PP

def ModelAbsolute : Prop :=
  ∀ pp : PP, pp.Model → ∃ o, pp.Absolute o ∧ o.Multiplicative

theorem assemblyStep_crystalline (h : ModelAbsolute) : ModelCrystalline := by
  intro pp hm
  obtain ⟨o, ho, _⟩ := h pp hm
  exact ⟨o, ho⟩

end OAI.NumberTheory.Transcendence.Deep.PP

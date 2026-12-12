module

public import OAI.NumberTheory.Transcendence.Deep.Frob.Honest
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPModel

/-!
Assembly propositions for the crystalline and integrality conclusions
of the comparison.
-/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.Deep.PP

def ModelCrystalline : Prop :=
  ∀ pp : PP, pp.Model → pp.Crystalline

def ModelHonest : Prop :=
  ∀ pp : PP, pp.Model → pp.Honest

end OAI.NumberTheory.Transcendence.Deep.PP

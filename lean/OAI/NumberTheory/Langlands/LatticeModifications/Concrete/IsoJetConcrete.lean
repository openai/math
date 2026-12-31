module

public import OAI.NumberTheory.Langlands.LatticeModifications.EditLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Acyclic

/-! # Choice of jet orientation -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open AG

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  (n : ℕ) (E : Type) [ChowBM k] [Biv (Space k)] [Orientation k]

@[expose] def JetSuccess (D : JetOrientation p k n E) : Prop :=
  letI := D
  ∀ [Finite E], JetOrientationLaws p k n E ∧ JetDigitLaw p k n E ∧ JetHomotopy p k n E

scoped instance jetOrientation : JetOrientation p k n E :=
  letI : Nonempty (JetOrientation p k n E) := ⟨⟨fun _ => 0, fun _ => 0⟩⟩
  Classical.epsilon (JetSuccess p k n E)

lemma jet_success (h : ∃ D, JetSuccess p k n E D) :
    JetSuccess p k n E (jetOrientation p k n E) :=
  Classical.epsilon_spec h

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete

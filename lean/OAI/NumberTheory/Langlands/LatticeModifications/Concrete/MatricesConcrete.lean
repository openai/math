module

public import OAI.NumberTheory.Langlands.MatricesLocalization
public import OAI.NumberTheory.Langlands.LatticeModifications.CrossLaws

/-! # Data choices for localization and crossing -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open AG

section

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  (n : ℕ) (E : Type) [ChowBM k] [Biv (Space k)] [Orientation k] [ChainOrientation p k n E]

@[expose] def MatrixSuccess (M : CorrMatrix p k n E) : Prop :=
  letI := M
  ∀ [Finite E], CorrMatrixLaws p k n E ∧ CorrMatrixFrob p k n E ∧
    MatrixFormula p k n E ∧ Fix.LocalizationTheorem p k n E

scoped instance matrix : CorrMatrix p k n E :=
  letI : Nonempty (CorrMatrix p k n E) := ⟨⟨0⟩⟩
  Classical.epsilon (MatrixSuccess p k n E)

lemma matrix_success (h : ∃ M, MatrixSuccess p k n E M) :
    MatrixSuccess p k n E (matrix p k n E) :=
  Classical.epsilon_spec h

end


variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] [PerfectRing k p]
  (n : ℕ) (E : Type) [BM (Space k)] [Biv (Space k)] [CorrMatrix p k n E]

@[expose] def CrossingSuccess (C : Crossing p k n E) : Prop :=
  letI := C
  CrossingLaws p k n E

scoped instance crossing : Crossing p k n E :=
  letI : Nonempty (Crossing p k n E) := ⟨⟨fun _ _ => 0⟩⟩
  Classical.epsilon (CrossingSuccess p k n E)

lemma crossing_success (h : ∃ C, CrossingSuccess p k n E C) :
    CrossingSuccess p k n E (crossing p k n E) :=
  Classical.epsilon_spec h

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete

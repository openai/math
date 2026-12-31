module

public import OAI.NumberTheory.Langlands.LatticeModifications.PanelNormalization.Panel

/-! Canonical ChainOrientation. Characterized by PanelNormalization
under suitable laws and finiteness hypotheses. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
noncomputable section
open AG

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p]
    [PerfectRing k p] (n : ℕ) (E : Type)
    [ChowBM k] [Biv (Space k)] [Orientation k]

abbrev PanelSpecified (i : ChainOrientation p k n E) :=
  letI := i; ∀ [Finite E], PanelNormalization p k n E

open Classical in
scoped instance chainOrientation : ChainOrientation p k n E :=
  if h : ∃ i, PanelSpecified p k n E i then h.choose else ⟨fun _ => 0⟩

lemma panelNormalized [Finite E] (h : ∃ i : ChainOrientation p k n E, letI := i; PanelNormalization p k n E) :
    PanelNormalization p k n E := by
  obtain ⟨i,hi⟩ := h
  have h : ∃ i, PanelSpecified p k n E i := ⟨i,fun {_} => hi⟩
  unfold chainOrientation
  rw [dite_eq_left h]
  exact h.choose_spec

end
end OAI.NumberTheory.Langlands.LatticeModifications.Concrete

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Epoch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.Tracer

/-!
# Approved epochs
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

abbrev Threshold := ∀ {R : Roster}, Shape R → ℕ

structure Reservoir where
  min : Threshold
  accept {R : Roster} {S : Shape R} {A : Ordnance S} (ν : A.D.Trace) (e : A.Epoch) : Prop

namespace Reservoir
variable (r : Reservoir)

structure Flows : Prop where
  issue {R : Roster} {S : Shape R} (A : Ordnance S) (ν : A.D.Trace) :
    S.RankOne → r.min S ≤ A.floor → A.D.Average ν → ∃ e : A.Epoch, r.accept ν e
  one {R : Roster} {S : Shape R} {A : Ordnance S} {ν : A.D.Trace} {e : A.Epoch} :
    r.accept ν e → S.RankOne
  average {R : Roster} {S : Shape R} {A : Ordnance S} {ν : A.D.Trace} {e : A.Epoch} :
    r.accept ν e → A.D.Average ν
  high {R : Roster} {S : Shape R} {A : Ordnance S} {ν : A.D.Trace} {e : A.Epoch} :
    r.accept ν e → r.min S ≤ A.floor

def raise (μ : Threshold) : Reservoir where
  min S := max (r.min S) (μ S)
  accept {_ S A} ν e := r.accept ν e ∧ μ S ≤ A.floor


variable {r}
lemma Flows.raise (h : r.Flows) (μ : Threshold) : (r.raise μ).Flows where
  issue A ν h1 h2 h3 := by
    obtain ⟨e,he⟩ := h.issue A ν h1 (le_of_max_le_left h2) h3
    exact ⟨e,he,le_of_max_le_right h2⟩
  one a := h.one a.1
  average a := h.average a.1
  high a := max_le (h.high a.1) a.2

end Reservoir
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

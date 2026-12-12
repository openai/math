module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.FlagPair

/-!
# Simultaneous splitting for two tapes

Non-TR. Bridge to FlagInterpolation.Tape.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

open Module Matrix FlagInterpolation

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
variable {F G : Tape K I}

private lemma present (h : OAI.NumberTheory.PadicHodge.FiniteFiltration F) :
    ∃ (a : Basis I K (I → K)) (d : I → ℤ), Dyad.flag a d = F := by
  obtain ⟨d,A,s⟩ := exists_shows h
  obtain ⟨a,ha,-⟩ := s.basis
  exact ⟨a,d,funext fun p => by
    rw [s.span p,ha,Dyad.flag,Set.image_eq_range]
    rfl⟩

private def cols (b : Basis I K (I → K)) : Matrix I I K :=
  of fun i j => b j i

private lemma seen {b : Basis I K (I → K)} {d : I → ℤ}
    (h : Dyad.flag b d = F) : Shows F d (cols b) := by
  refine (shows_span_iff
    (linearIndependent_cols_iff_isUnit.mp b.linearIndependent)).mpr ?_
  intro p
  rw [← h,Dyad.flag,Set.image_eq_range]
  rfl

lemma shows_two (f : OAI.NumberTheory.PadicHodge.FiniteFiltration F) (g : OAI.NumberTheory.PadicHodge.FiniteFiltration G) :
    ∃ (d e : I → ℤ) (A : Matrix I I K), Shows F d A ∧ Shows G e A := by
  obtain ⟨a,d,rfl⟩ := present f
  obtain ⟨c,e,rfl⟩ := present g
  obtain ⟨_,_,_,h,k⟩ := Dyad.common a c d e
  exact ⟨_,_,_,seen h,seen k⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

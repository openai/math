module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voyage.Breeze
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voyage.Harbor
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Meshed.Saw

/-!
# Reset and the Jordan Breeze theorem
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voyage

open Arena

open Sparse Restr Incidence Real
open scoped Ac

variable {V A G : Type} [Fintype A] [Finite G] [Nonempty G] {P : PhaseData G}
variable {C : Ac.{0}} [Abel C] [Measured C]

private theorem resets (s : Sky C V A P) : Resets s := by
  intro m full δ _ I small p y a addr le eq hy u hu
  have hw := (m.high_pos hu).le
  have left (i) : m.Q.I.lo ≤ (m.Q.pieceBand P i).left := by
    rw [m.sheet.left_pieceBand]
    exact (m.sheet.partition.le _).1
  have h := s.base.wild.reset addr le eq hy p.ok.hub
    (fun _ => m.Q.highOrd u) _ (fun _ => hw) (s.piece_short m)
    (m.sheet.apart s.base.phase _) (mul_nonneg hw (Nat.cast_nonneg _))
    (fun t r => m.sheet.fold s.base.phase hw t (by simp [full.1]))
    left I.le
  dsimp only at h
  rw [m.sheet.fill s.base.phase full.1] at h
  constructor
  · intro e
    exact h.1 (small.trans (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le))
  · intro e
    exact h.2 (small.trans (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le))

theorem breeze (h : Assembly) : Breeze := by
  intro _ _ _ _ _ _ _ _ _ _ s _ _ _ a
  exact a.dd (resets s) h

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voyage

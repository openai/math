module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Hook
import OAI.NumberTheory.Langlands.MassBasic

/-!
# Hook to seat
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

lemma Hook.up {r : Schedule} {n : ℕ} {X Y : Inn}
    {c : Cable r.G.d X.dial Y.dial}
    {F : X.slot.Coef ⥤ Y.slot.Act}
    {S : X.slot.Act ⥤ Y.slot.Act}
    {β : (X.slot.Γ (r.G.label n) ⋙ F) ⟶ S}
    (hook : Hook r n c β)
    {b : Book} (seat : b.Seat r.G X.slot) :
    ∃ π M, 1 ≤ M ∧ c.Seat S π (Y.stand r n) M ∧
      c.Loaded π (Y.stand r n) M β := by
  obtain ⟨⟨m, m1, gives⟩, ex, π, disp, source, sq⟩ := hook
  let M := max m (m * b.rates.eval I 1)
  have le : m ≤ M := le_max_left ..
  refine ⟨π, M, m1.trans le, ⟨ex,disp,?_,?_⟩, ⟨sq, ?_, ?_⟩⟩
  · intro v
    obtain ⟨_,j,_⟩ := sq v
    exact ⟨j⟩
  · intro u hu v
    obtain ⟨i⟩ := source u hu v
    refine ⟨_, ⟨i.symm⟩, _, ?_, (gives _).2⟩
    refine le_trans (mul_le_mul_of_nonneg_left (seat.budget.eval I hu v) (by linarith)) ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) ((X.slot.P I).mass_nonneg _)


  · intro a
    exact (gives a).1.trans (mul_le_mul_of_nonneg_right le (X.slot.Q.mass_nonneg _))
  · intro a
    exact ⟨_, ⟨Iso.refl _⟩, _,
      mul_le_mul_of_nonneg_right le (X.slot.Q.mass_nonneg _), (gives a).2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep

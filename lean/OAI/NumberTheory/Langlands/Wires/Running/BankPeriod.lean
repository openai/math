module

public import OAI.NumberTheory.Langlands.Wires.Running.RunPP
public import OAI.NumberTheory.Langlands.Wires.Lattice
import OAI.NumberTheory.Langlands.RunBurrow

/-!
# Period support control
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Wires

open scoped Ac

universe u

variable {N C : Ac.{u}} [Tensor N] [Abel C] [Depths C] [Measured C]
    [ExtensionKit.{u,u}] {W : Wires N C} [W.Rich]
    {S : Store} (R : W.Running S) {X Y : N} {t : ℝ}

theorem Running.move_period (m : S.Move) {f : W.Mat X Y} (h : W.Period f t) :
    W.Period (R.stored.move m f) t where
  rank := h.rank
  delay := by
    have := h.delay
    unfold Delay at *
    rw [R.coeff_move, this, Stored.move_zero]
  reaches d := by
    have := R.moveSb_mono m (h.reaches d)
    rwa [R.moveSb_D, R.moveSb_range, ← R.coeff_move] at this

theorem Running.bank_period {r : S.Region} (b : S.Bank r) (X : N) (t : ℝ) :
    ∃ f : W.Mat X X, R.stored.Supports r f ∧ W.Period f t := by
  obtain ⟨f,h⟩ := W.exists_period X t
  obtain ⟨m,p⟩ := b
  exact ⟨_, ((R.stored.supports_top f).move m).mono p, R.move_period m h⟩

end OAI.NumberTheory.Langlands.Wires

module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.Clouds
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Complexity
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Mark

/-!
# The L interface for E and D

Archimedean protocol obstruction with bounded sensitivity exponent
and effective threshold.
-/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.MumfordTate.L.Arch
open Matrix

def Claim : Prop :=
  ∃ e h : ℕ, 0 < e ∧
  ∀ (T F : Type) [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F] [Nonempty T]
    (C : Core T F) (ρ : GQ →* GL T ZHat),
    AllLevels C ρ →
  ∀ (B : ℕ), C.Complexity B →
  ∀ (a cost : ℝ), 1 ≤ a → Real.exp^[h] (2 + (B:ℝ) + a) ≤ cost →
    Bound C.P ρ e a cost

end OAI.NumberTheory.Transcendence.MumfordTate.L.Arch

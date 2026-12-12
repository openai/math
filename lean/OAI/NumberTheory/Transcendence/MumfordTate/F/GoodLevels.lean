module

public import OAI.NumberTheory.Transcendence.MumfordTate.F.FAppend
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Mark

/-!
# Measuring with good reduction: the finite-cover side

Part of the interface between measurements and the Frobenius argument.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.F

open Matrix L

variable {T F : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]

/-- Every level coprime to `p` is achievable with a finite étale cover with
good reduction at `p`. -/
def GoodLevels (C : Core T F) (ρ : GQ →* GL T ZHat) (p : ℕ) : Prop :=
  ∀ (n : ℕ) [NeZero n], p.Coprime n →
    ∃ l : Level C ρ n, GoodModel C.toBase l.A p

end OAI.NumberTheory.Transcendence.MumfordTate.F

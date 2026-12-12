module

public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.BettiSpec

/-! Input to finite Galois algorithm. -/

public section

open AlgebraicGeometry
namespace OAI.NumberTheory.Transcendence.Refine

class LocalBettiEffaceable : Prop where
  eff {m : ℕ} [NeZero m] (n : ℤ) (hn : 0 < n) (X : SchFT ℚ) :
    LocallyEffaceable (Sp.pt (algebraMap ℚ ℂ)) (ZMod m) n X

end OAI.NumberTheory.Transcendence.Refine

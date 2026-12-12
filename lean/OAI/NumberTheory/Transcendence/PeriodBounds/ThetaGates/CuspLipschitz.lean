module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ThetaMatrix

/-!
# Cusp Lipschitz formula even across gates
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

/-- Comparing two grid sizes, frames, etc. at fixed nonzero frequency
(with the same lift). Compare coordinates in the respective cusp charts. -/
@[expose] public def CuspCompatibility : Prop :=
  ∀ (l k : Level) (b c : Frame) (w : l.Half) (u : k.Half)
    (f : l.F) (g : k.F) (p : l.A) (q : k.A) (j : Bool),
    p ≠ 0 → q ≠ 0 → w.val p = u.val q →
    ∀ v : Plane ℤ,
    |l.order b w f p j - k.order c u g q j| ≤
      2 * dist (l.coord b f) (k.coord c g + inc v)

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

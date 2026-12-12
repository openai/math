module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Arc

/-!
# Fiber coordinates in a patch

Also see Optics for stronger analytic statements. Backing around *Arithmetic estimates* L19654–78.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

class Torch : Prop where
  coords {H J : Hall} {f : Hom J H} {σ : Type} [Finite σ]
      (B : Patch σ f) (y : H.Pt) :
    IsLocalHomeomorph (fun x : {x : J.Mark // f.pt (J.loc x) = y} =>
      fun i => J.eval x.val (B.coord i))

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

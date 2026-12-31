module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Gild

/-!
# Approaching a positive width

The strict/loose distinction here is just whether an eventual lower bound
at the target is imposed on all the words.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Referee

open scoped Ac

open PIT FullTest Supply Filter

set_option autoImplicit false

variable {I : Type} {M : Machine I}

/--
`b = false` strict; `b = true` loose.
-/
structure Warm (s : Station I) (b : Bool) (y : Qty)
    (m : I → Marker) (a : Batch M.N) : Prop extends Twinkle s (fun c => y c) m a where
  white : s.F.White y
  gate : ∀ᶠ i in s.U.f, s.Gate (m i)
  spare : RoleSpare s.U a.use
  strict : b = false → ∀ᶠ i in s.U.f, ∀ j, y ≤ (word ((a i).term j)).width

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Referee

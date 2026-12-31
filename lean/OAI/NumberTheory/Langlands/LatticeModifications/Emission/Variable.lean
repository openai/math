module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Dawn

/-!
# Variation of Year width
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply PIT
variable {L : Ac.{0}} [Tensor L]
variable {S : Script} {X : Type}
variable {I : Type}

/-- Fixed script and bench, varying lamp and fixed buttons. -/
structure Variable (L : Ac.{0}) [Tensor L] (S : Script) (X : Type) where
  ref : Year L S
  lamp : X → Lamp ref.bench
  buttons : ref.Buttons

namespace Variable

variable (v : Variable L S X)

abbrev year (x : X) : Year L S :=
  { v.ref with lamp := v.lamp x }

abbrev years (d : I → X) : Years L (S.theme I) :=
  fun i => v.year (d i)

abbrev coupon (d : I → X) : (v.years d).Buttons := fun _ => v.buttons

end Variable

end OAI.NumberTheory.Langlands.LatticeModifications.Emission

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry
public import OAI.NumberTheory.Langlands.Transverse.Saw

/-!
# Extra reserves for fabrication
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

open Supply Dust

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {W : WireSys B.N}

open Transverse

namespace Foundry

variable (g)

abbrev mass (X : B.N) := g.rank X.op

abbrev pinSaw (w : Sigils) := ruler g.mass ((B.lib S).v w) (g.ribbon.v w).unop

structure Reserve : Prop where
  page (w : Sigils) : w.Nonempty → (g.pinSaw w).Good g.mass
  battery : g.rank g.battery = 1
  col (X) : X ∈ g.furnace.testSet → ∀ Y, FitsIn g.battery Y → (ruler g.rank X Y).Good g.rank

end Foundry
end OAI.NumberTheory.Langlands.LatticeModifications

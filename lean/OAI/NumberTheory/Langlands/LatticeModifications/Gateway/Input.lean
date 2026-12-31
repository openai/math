module

public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Menu
public import OAI.NumberTheory.Langlands.LatticeModifications.Linen.Certificate
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.AtlasAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Rig

/-!
# Inputs to the Gateway criteria

We will ask for a marker credential `Marco` and direct alignment at
the station shape.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gateway

set_option autoImplicit false

open Moray Wall
open scoped AG.Concrete

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
    {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}

section

variable {c : (g.shape g.base).Center} {z : c.Quill} {s : c.Pavilion} {q : c.Ink}

/-- Marker credential, keeping the chosen jamboree. -/
structure Marco (M : Salon g) (j : c.Jamboree z s q) : Prop where
  closed : AG.ClosedImm (Linen.pin (c.trim z))
  chart : z.Fits s
  proper : s.Proper
  graph : c.Spec z q
  fits : Linen.Fits (c.trim z) c.idx j.maker
  eq : ∃ Y, M = Salon.marker j Y

theorem Marco.maker {M : Salon g} {j : c.Jamboree z s q} (h : Marco M j) :
    M.flare.maker = j.maker := by
  rcases h.eq with ⟨_, rfl⟩
  rfl

end

/-- Direct alignment at the given shape; `J` specifies the first block. -/
def Direct (g : Rise l Unit) (J : S.Leg → Bool) (m : S.Emb → ℕ) : Prop :=
  ∀ z, (⟨g.y (), z⟩ : l.Quake).Arranged false J m

abbrev Direct.rig {J m} (h : Direct g J m) : l.Rig :=
  ⟨_, _, _, _, h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Gateway

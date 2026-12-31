module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.DustCost
public import OAI.NumberTheory.Langlands.LatticeModifications.CubeBoard
public import OAI.NumberTheory.Langlands.LatticeModifications.Mirror.Mirror

/-!
# Winning mills

Binary dust axes and their components as multipliers over actual windows.
`Gold` encapsulates state needed even before we can make steam.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dust.Mill
open scoped Ac

variable {α ι : Type}

section

variable {N : Ac.{0}} [Tensor N] (m : Mill N α)

abbrev double (j : Finset α) := bip (m.b.v j) (m.b.v j)

/-- Paired multiplier. -/
def duo (H : Finset (Finset α)) (j) : Spigot (m.double j) :=
  ⟨_, m.r.turn H j⟩

/-- Component multiplier. -/
def solo (H : Finset (Finset α)) (j) (k : Bool) : Spigot (m.b.v j) :=
  ⟨_, m.turn H j k⟩

/-- Mixer for axes j in H. -/
def duos (H : Finset (Finset α)) (j : ι → Finset α) :
    Mirror.Mixer (fun i => m.double (j i)) :=
  ⟨_, fun i => m.r.turn H (j i)⟩

def solos (H : Finset (Finset α)) (j : ι → Finset α) (k : ι → Bool) :
    Mirror.Mixer (fun i => m.b.v (j i)) :=
  ⟨_, fun i => m.turn H (j i) (k i)⟩

end
variable [DecidableEq α]

/-- Winning actual mill. -/
structure Gold (A : Mirror.Gear) (m : Mill A.N α) (F : Finset α) : Prop where
  ready : A.On
  valid : m.Valid F
  light : m.Light A.c.rank F
  duo_star {H j} : H ⊆ F.powerset → j ∈ H →
    A.g.Star (tUnit _) ⊤ (m.duo H j)
  solo_star {H j} : H ⊆ F.powerset → j ∈ H →
    ∀ k, A.g.Star (tUnit _) ⊤ (m.solo H j k)

end OAI.NumberTheory.Langlands.LatticeModifications.Dust.Mill

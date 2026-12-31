module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Defer
public import OAI.NumberTheory.Langlands.BUP.Map

/-!
# The delay arrow
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

open CategoryTheory

variable {ι κ : Type} {M : Lab κ} (V : Venue M) (L : Lab ι) (p : Route ι κ)

/-- Diagonal into a deferred venue. This arrow needn't show the prices of
either venue (e.g. if `p` stays on a face), but it quotes on corresponding
points of closed tubes. -/
def delay : V.C ⟶ (V.defer L p).C :=
  (V.deferCat L p).bup.roll fun _ => 𝟙 V.C

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

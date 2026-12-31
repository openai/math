module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fire.Fire
public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Thermostat

/-!
# Chimney for badge cube tests

In addition to the hypotheses needed for thermostat, we can see all words
and have a dominance property at the palette of the actor. Then Ashes
on the actual windows yields Ashes at the actor.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln

open Supply Vacuum Fire Filter Topology

def Rings {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C] (G : Palet N C) : Prop :=
  ∀ {X : N} {x y : Spigot X}, Fire.Open G.rank x → G.rank y.carrier = 1 → G.Beats x y

structure Soot {I : Type} (U : UFrame I) (S : Shelf) (r : I → RateCard) (s : I → Stove) :
    Prop where
  burns : ∀ᶠ i in U.f, (s i).Burns S
  speed {x y : Badge} :
    x ∈ S.inventory → y ∈ S.inventory → x.slot = y.slot → S.slower x y →
      Tendsto (fun i => (r i).rate x / (r i).rate y) U.f (𝓝 0)
  rings : ∀ᶠ i in U.f, Rings (s i).G
  press : ∀ᶠ i in U.f, ∃ M : (s i).Press, ∀ {X}, X ⊆ S.inventory →
    M.View _ ((s i).ker X) ((s i).view X)
  small {X} : X ⊆ S.inventory →
    AtMost (era U s) (fun w => (s w.1).error X w.2 / (r w.1).unit X) 0


class Flue : Prop where
  ashes {I : Type} {U : UFrame I} {S r s d} : Soot U S r s →
    Ashes (era U s) S d (fun w => r w.1)
      (fun w => ((s w.1).A w.2).c.counter) (fun w => ((s w.1).h w.2).book) →
    Ashes U S d r (fun i => (s i).G.counter) (fun i => (s i).g.book)

end OAI.NumberTheory.Langlands.LatticeModifications.Kiln


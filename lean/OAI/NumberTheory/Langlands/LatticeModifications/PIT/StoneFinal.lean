module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare.HandLaw.BareLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.StoneRise
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GlassStone

/-!
# Final keystone link

Using open water and harbor: every Regular office works for reading.
In particular the unary clearance laws, general reader and bare
viewer.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

variable [OpenWater] [HarborCore]

theorem Keystone.laws {I D ι : Type} [AddCommGroup D]
    {M : Machine I} {e : Edict M D ι} {o : Office M D}
    (K : Keystone e o) : o.Laws e :=
  (HarborCore.write
    (K.aboard.sail.ward o.duo e.head K.basic.heading K.regular.toRates K.regular.stretch)
    K.basic K.appro).laws

variable [BidLaw]

theorem keystoneLaw_follows : KeystoneLaw where
  kept K := K.kept K.laws

theorem bareHandLaw_follows [Bare.Hand] : Bare.HandLaw where
  kept h K := Bare.glass_kept h K K.laws

end OAI.NumberTheory.Langlands.LatticeModifications.PIT

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Census
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Voltage
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid

/-!
# Reading the exchange dye
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

namespace Census

structure Sparking (c : Census) : Prop where
  sparks {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {B : Type} [Fintype B] [DecidableEq B] {g : Rise l B}
    {D : Diadem g} {k : Crown D} (hk : c.accept k) {z} (fit : D.Fits z)
    (legal : ∀ i, (g.quake z i).Legal)
    (X : D.Rig) (hx : k.on X)
    (x : g.Sites z) (d : (l.setting B).Stone) (w : g.Panel → ℝ) :
    X.M.read X.r D.stamp.t (Rise.strings g.base x) d ((k.dye X hx).right w) =
      ∑ j, w j * (g.quake z j.1).vchg (x j.1) j.2

end Census
end OAI.NumberTheory.Langlands.LatticeModifications

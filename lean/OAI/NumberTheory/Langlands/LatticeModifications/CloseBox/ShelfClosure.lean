module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.WageShelfLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Perennial
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw

import OAI.NumberTheory.Langlands.LatticeModifications.OrthoShelfLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.SconceClosure
import OAI.NumberTheory.Langlands.BT.CAT

/-!
# Closure for ordinary saturation

Composition from local proofs and imported closures.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.CloseBox

universe u
variable {F : Type} [Field F] [NumberField F]

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes} {f : Fleet R p}
  {S : FieldSetup F}

theorem shelfLaw (rig : f.Rigorous) (sweep : Fleet.SweepLaw.{0} f)
    (hd : 0 < S.clock.totalDim) (hs : S.Strong p) (l : S.Scope p) :
    f.ShelfLaw l FieldSetup.Scope.Quake.InSeason := by
  exact rig.shelfLaw (Closure.shelfSingle rig sweep hd hs l)

theorem shelfLawDivided (rig : f.Rigorous) (sweep : Fleet.SweepLaw.{0} f)
    (hd : 0 < S.clock.totalDim) (hs : S.Strong p) (l : S.Scope p) :
    f.ShelfLaw l FieldSetup.Scope.Quake.Divided := by
  exact rig.shelfLaw (Closure.shelfSingleDivided rig sweep hd hs l)

theorem shelfLaw₀ (rig : f.Rigorous) (sweep : Fleet.SweepLaw.{0} f)
    (hs : S.Strong p) (l : S.Scope p) :
    f.ShelfLaw l FieldSetup.Scope.Quake.InSeason := by
  exact rig.shelfLaw (Closure.shelfSingle₀ rig sweep hs l)

theorem shelfLawDivided₀ (rig : f.Rigorous) (sweep : Fleet.SweepLaw.{0} f)
    (hs : S.Strong p) (l : S.Scope p) :
    f.ShelfLaw l FieldSetup.Scope.Quake.Divided := by
  exact rig.shelfLaw (Closure.shelfSingleDivided₀ rig sweep hs l)

end OAI.NumberTheory.Langlands.LatticeModifications.CloseBox

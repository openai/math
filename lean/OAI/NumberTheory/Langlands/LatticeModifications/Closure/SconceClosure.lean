module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.ShelfSingle
public import OAI.NumberTheory.Langlands.LatticeModifications.Perennial
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.LightsClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.TollBridgeClosure
import OAI.NumberTheory.Langlands.BT.CAT

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {N : LabelKit} {R : RateAtlas N}
  {f : Fleet R p}

open FieldSetup.Scope

theorem shelfSingleDivided₀ (rig : f.Rigorous) (sw : f.SweepLaw.{0})
    (hs : S.Strong p) (l : S.Scope p) :
    f.ShelfSingle l Quake.Divided := by
  have := haveLocale
  have := Campaign.warrantLaw_supply.{0,0}
  intro I U ci y r C ab dep m len co se ta st wi D v P A has n valid
  exact (sconceLights rig sw hs l).shelfSingle rig r D has n valid

theorem shelfSingle₀ (rig : f.Rigorous) (sw : f.SweepLaw.{0})
    (hs : S.Strong p) (l : S.Scope p) :
    f.ShelfSingle l Quake.InSeason := by
  intro I U ci y r C ab dep m len co se ta st wi D v P A has n valid ok
  exact shelfSingleDivided₀ rig sw hs l r D has n valid fun z hz => (ok z hz).divided

-- Keep declarations with `dim` binder for compatibility only.
set_option linter.unusedVariables false in
theorem shelfSingleDivided (rig : f.Rigorous) (sw : f.SweepLaw.{0})
    (dim : 0 < S.clock.totalDim) (hs : S.Strong p) (l : S.Scope p) :
    f.ShelfSingle l Quake.Divided := by
  exact shelfSingleDivided₀ rig sw hs l

set_option linter.unusedVariables false in
theorem shelfSingle (rig : f.Rigorous) (sw : f.SweepLaw.{0})
    (dim : 0 < S.clock.totalDim) (hs : S.Strong p) (l : S.Scope p) :
    f.ShelfSingle l Quake.InSeason := by
  exact shelfSingle₀ rig sw hs l

end OAI.NumberTheory.Langlands.LatticeModifications.Closure

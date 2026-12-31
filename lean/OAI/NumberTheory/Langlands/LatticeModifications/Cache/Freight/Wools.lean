module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock.WoolSelf
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock.Up.WoolClimb
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock.Aloft.WoolLaunch

/-! # The wool law from the freight stores -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open scoped Ac
open PIT Supply Filter Cuisine Emission Tube Antennas Gear Stereo ArithmeticShtukas Jewel _root_.CategoryTheory
open scoped Stores

theorem wools [Stores] : WoolLaw where
  wool H Ω _ e :=
    { reel := Dock.reel H Ω e
      roll := Dock.roll H Ω e
      slide := Dock.Up.slide Ω e
      fly f := Dock.Aloft.liftOff Ω e f }

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Winnings
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.Perennial
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.SonataClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Files
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.RadiantClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Reservoir
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.CitrusClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseBox.ShelfClosure

/-! Activating `Winnings` (double bank). -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure

variable {F : Type} [Field F] [NumberField F]

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes} {f : Fleet R p}
  {S : FieldSetup F}

theorem winnings₀ (rig : f.Rigorous) (sweep : Fleet.SweepLaw.{0} f)
    (hs : S.Strong p) (l : S.Scope p) :
    f.Winnings l FieldSetup.Scope.Quake.InSeason := by
  open scoped AG.Concrete Concrete in
    intro _ _ _ _ t A hv
    have : Wall.Reservoir.wellspring.full.NeBot := Wall.Reservoir.wellspring_neBot
    obtain ⟨r,fits,rad⟩ := (Wall.Reservoir.wellspring.fits.and radiant).exists
    exact PressureRoots.winnings
      (CloseBox.shelfLaw₀ rig sweep hs l)
      (PressureRoots.files (citrus_basic r fits.toFlows) (fun _ h => h.divided))
      (drum rig sweep l _ rad .double (.inl rfl)) t hv

theorem winnings (rig : f.Rigorous) (sweep : Fleet.SweepLaw.{0} f)
    (hd : 0 < S.clock.totalDim) (hs : S.Strong p) (l : S.Scope p) :
    f.Winnings l FieldSetup.Scope.Quake.InSeason := by
  let _ := hd -- compatibility argument
  intro _ _ _ _ r A hr
  exact winnings₀ rig sweep hs l r hr

end OAI.NumberTheory.Langlands.LatticeModifications.Closure

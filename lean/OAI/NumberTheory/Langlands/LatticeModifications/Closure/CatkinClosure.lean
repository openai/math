module

public import OAI.NumberTheory.Langlands.LatticeModifications.Catkin.Law
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Resolution
import OAI.NumberTheory.Langlands.LatticeModifications.Catkin.Activate
import OAI.NumberTheory.Langlands.LatticeModifications.Catkin.Dry
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.ParadeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.VitalClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.TollBridgeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseBox.SeedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Close.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Close.EchoClosure
import OAI.NumberTheory.Langlands.BT.CAT

/-!
# Closing contact pricing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {N : LabelKit} {R : RateAtlas N}
  {f : Fleet R p}

theorem catkin (rig : f.Rigorous) (sw : f.SweepLaw.{0}) (hs : S.Strong p) (l : S.Scope p) :
    Catkin.Law f l := by
  obtain ⟨_,h⟩ := exists_parade l
  have := haveTrajectory
  have := Campaign.warrantLaw_supply.{0,0}
  have := ShellProof.shellAPI
  have := Rates.Close.agencyAPI
  have echo : ∀ᶠ s in Filter.atTop, Catkin.Echo f S s := by
    filter_upwards [Rates.Close.setup_mimeLaw f.tuner S.chassis] with s h
    intro G Q; exact h
  intro L fit K _ M
  exact Catkin.activate rig h.toBasic h.toRadiant (vital rig sw hs l)
    (CloseBox.clarity rig l) rig.priceLaw echo (Catkin.climatic S.roofs l) M

end OAI.NumberTheory.Langlands.LatticeModifications.Closure

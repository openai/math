module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Locomotive
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.SampleMileage
public import OAI.NumberTheory.Langlands.Law.Join

import OAI.NumberTheory.Langlands.LatticeModifications.TackPackMotor
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.MailMileage
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.CurtainClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.BareLaw.BareClosure
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloseHall
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloseAlbum
import OAI.NumberTheory.Langlands.Law.CoreClosure

/-!
# Campaign calibration mileage
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open LatticeModifications Emission Lab

attribute [local instance]
  DG.moritaLaw Lab.BookLaw.proved Price.InitialAPI.proved
  DayLaw.proved sealLaw bareDepotLaw haveHallLaw haveAlbumLaw

set_option backward.isDefEq.lazyProjDelta false in
theorem haveMileage {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    [TensorMeasured N] [AllLengths N]
    (join : Law.JoinPrinciple N) : DriveLaw N ∧ SampleMileage N := by
  have := CurtainLaw.proved join
  have := Ocarina.BareLaw.proved join
  have := CurtainSampleLaw.proved join
  have dr : DriveLaw N := by
    refine driveLaw_of ?_ (by intro _ _ _ _ _ _ _ _ _ _ _ _ g; exact HallLaw.dense g)
    intro _ K _ I S U _ x k h c p s F m i
    obtain ⟨_,a⟩ := i
    exact Ocarina.BareLaw.patron (k := h.cart)
      (fun i => ⟨(k.seq (x i).wires).monoidal, (h i).rote⟩) a c
  have pack : Condense N := by
    intro I i U L V _ d x s stock purse festive curtain
    obtain ⟨t,a,b,c⟩ := CurtainSampleLaw.sample (B := Catalog.family U V) (N := N) s stock.inPrint
      (.of_forall fun _ => rfl) (.of_forall festive)
    exact ⟨t,a,c x purse.cash (.of_forall curtain),b⟩
  have sm : SampleMileage N := sampleMileage_of pack
    (by intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h c; exact (AlbumLaw.archive c h).dense)
  exact ⟨dr,sm⟩

end OAI.NumberTheory.Langlands.LatticeModifications

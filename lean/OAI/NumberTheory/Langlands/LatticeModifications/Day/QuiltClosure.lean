module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Quilt
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.QuiltProof
import OAI.NumberTheory.Langlands.LatticeModifications.Day.StitchbackClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Single.RecordChangeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Weather
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Morning.MorningClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch

/-!
# Station supply comparison through Day
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open _root_.Filter
open scoped AG.Concrete Concrete

theorem quilt [DayKit] [Reamp.{0}] [DG.Db.Law] :
    ∀ᶠ t in daytime, Plaza.Quilt t.W t.r t.d := by
  filter_upwards [stitchback, Solo.weather] with t sew h
  have := themeGrow
  have := Emission.bareDepotLaw
  have := Single.recordChangeAPI
  have := h.1
  have := Solo.Morning.proved t.W
  apply Plaza.Quilt.of_stitchback sew
  intro _ _ K _ hk
  exact (Solo.Morning.bright K.p hk.attained).inert

end OAI.NumberTheory.Langlands.LatticeModifications.Day

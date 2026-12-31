module

public import OAI.NumberTheory.Langlands.Labelled
public import OAI.NumberTheory.Langlands.Period.Closure
import OAI.NumberTheory.Langlands.WeightMonodromy.Labels.HodgeProof
import OAI.NumberTheory.Langlands.WeightMonodromy.AwayFinal
import OAI.NumberTheory.Langlands.WeightMonodromy.Components
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Final
import OAI.NumberTheory.Langlands.WeightMonodromy.GenericClosure
import OAI.ArithmeticGeometry.Langlands.GlobalClosure
import OAI.NumberTheory.Langlands.Period.Canonical.HTClosure
import OAI.ArithmeticGeometry.Langlands.Geo.Canonical.Closure
import OAI.NumberTheory.Langlands.LocalWD.Canonical.TheoryClosure
import OAI.NumberTheory.Langlands.PNT.ClosureDensity
import OAI.ArithmeticGeometry.Langlands.SplitGenericBasic
import OAI.NumberTheory.Langlands.TraceDense

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open ArithmeticGeometry.Langlands

open scoped Period.Canonical
open scoped Geo.Canonical LocalWD.Canonical

theorem Labels.splitGeneric_neBot : splitGeneric.NeBot := by
  have := PNT.frobeniusDensity
  apply splitGeneric_neBot_of_powerSaving
  intro K _ _
  exact powerSavingPlaces_neBot K

theorem labelledAPI : LabelledAPI := by
  have := goodPrimeTheorem
  have := goodPrimeConsequences
  have := Hodge.Weighted.arithmeticTheorem
  have := genericAPI
  have := avatarAPI
  have := Labels.splitGeneric_neBot
  exact Labels.labelled

end OAI.NumberTheory.Langlands.WeightMonodromy

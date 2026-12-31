module

public import OAI.NumberTheory.Langlands.FestivalAPI
import OAI.NumberTheory.Langlands.LatticeModifications.FestivalProof
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Closure
import OAI.NumberTheory.Langlands.Digit.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.LightClosure

namespace OAI.NumberTheory.Langlands.LatticeModifications.Festival.Close

public theorem tunerAPI : TunerAPI := by
  exact _root_.OAI.NumberTheory.Langlands.LatticeModifications.tunerAPI

open Compression

public theorem festivalAPI : FestivalAPI := by
  let : ThermalAPI := Compression.Closure.thermalAPI
  let : ThermalNaturalAPI := Compression.Closure.thermalNaturalAPI
  let : Digit.API := Digit.api
  let : LightAPI := Compression.lightAPI
  exact _root_.OAI.NumberTheory.Langlands.LatticeModifications.festivalAPI

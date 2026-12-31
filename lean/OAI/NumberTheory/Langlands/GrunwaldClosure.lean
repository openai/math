module

public import OAI.NumberTheory.Langlands.GrunwaldAPI
import OAI.NumberTheory.Langlands.Grunwald.Marker
import OAI.NumberTheory.Langlands.PNT.ClosureDensity

/-! Grunwald API from Frobenius density and Kummer theory. -/

public theorem OAI.NumberTheory.Langlands.grunwaldAPI : GrunwaldAPI :=
  letI := PNT.frobeniusDensity
  Grunwald.assembled

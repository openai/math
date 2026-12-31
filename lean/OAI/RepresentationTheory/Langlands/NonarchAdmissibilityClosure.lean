module

public import OAI.NumberTheory.Langlands.NonarchAdmissibility
import OAI.NumberTheory.Langlands.HilbRep.NonarchCorner

open OAI.NumberTheory Langlands

public theorem OAI.RepresentationTheory.Langlands.hasNonarchAdmissibility : HasNonarchAdmissibility := by
  exact HilbRep.nonarch_theory

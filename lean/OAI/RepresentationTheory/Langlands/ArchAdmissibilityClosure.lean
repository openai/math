module

public import OAI.NumberTheory.Langlands.ArchAdmissibility
import OAI.NumberTheory.Langlands.HilbRep.ArchCorner

open OAI.NumberTheory Langlands

public theorem OAI.RepresentationTheory.Langlands.hasArchAdmissibility : HasArchAdmissibility := by
  exact HilbRep.arch_theory

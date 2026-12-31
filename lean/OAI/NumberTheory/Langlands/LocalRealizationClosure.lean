module

public import OAI.NumberTheory.Langlands.StarSample
import OAI.CategoryTheory.Langlands.StarSampleProof
import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.NumberTheory.Langlands.WindowProof
import OAI.NumberTheory.Langlands.LawProof

namespace OAI.NumberTheory.Langlands

universe u

public noncomputable opaque RealizationKit.proved [GenericSeed.{u}] : RealizationKit.{u} :=
  inferInstance

public theorem StarSampleKit.proved : StarSampleKit.{u} :=
  inferInstance

end OAI.NumberTheory.Langlands

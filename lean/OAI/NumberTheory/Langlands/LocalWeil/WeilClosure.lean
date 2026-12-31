module

public import OAI.NumberTheory.Langlands.IndFiniteAPI
public import OAI.NumberTheory.Langlands.Ram.ExtensionLaws
import OAI.NumberTheory.Langlands.Ram.ExtensionClosure
import OAI.NumberTheory.Langlands.ParamFamilyClosure
import OAI.NumberTheory.Langlands.RamExtension

public section

namespace OAI.NumberTheory.Langlands.LocalWeil

lemma indFiniteAPI_of [Param.ExtensionAPI] [Ram.ExtensionLaws] : IndFiniteAPI where
  indFinite_map f hf := (extension_map f hf).indFinite f.base hf rfl rfl

lemma indFiniteAPI : IndFiniteAPI :=
  @indFiniteAPI_of Param.extensionAPI Ram.extensionLaws

end OAI.NumberTheory.Langlands.LocalWeil

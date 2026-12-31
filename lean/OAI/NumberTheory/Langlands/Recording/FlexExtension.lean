module

public import OAI.NumberTheory.Langlands.Recording.Tests
public import OAI.NumberTheory.Langlands.AF.Scales

/-! # Flexible category extension interface -/

public section

namespace OAI.NumberTheory.Langlands.Recording

/-- Availability of an object of length in (0,1). -/
@[expose] def SmallBattery (C : Ac.{0}) [Abel C] [Measured C] : Prop :=
  ∃ X : C, 0 < len C X ∧ len C X < 1

variable {C D : Ac.{0}} [Abel C] [Measured C]

lemma SmallBattery.via [Abel D] [Measured D] (h : SmallBattery C)
    {f : AF C D} (hf : f.Scales 1) : SmallBattery D := by
  obtain ⟨X,h⟩ := h
  exact ⟨f X, by rwa [hf.len_eq]⟩

lemma smallBattery_of_allLengths [AllLengths C] : SmallBattery C := by
  obtain ⟨X,h⟩ := AllLengths.exists_len (C := C) (1 / 2) (by norm_num)
  exact ⟨X, by rw [h]; norm_num⟩

/-- Flexible extension interface. -/
class HasFlexExtension : Prop where
  extend {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [TensorMeasured C] [QLinear C]
    (h : SmallBattery C) :
    ∃ (D : Ac.{0}) (_ : Tensor D) (_ : Abel D) (_ : Measured D) (_ : TensorMeasured D)
      (_ : QLinear D) (_ : LengthComplete D) (_ : Flex D) (f : TFun C D), f.Scales 1

end OAI.NumberTheory.Langlands.Recording

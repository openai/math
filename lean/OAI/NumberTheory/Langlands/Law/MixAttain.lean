module

public import OAI.NumberTheory.Langlands.Mixing
public import OAI.NumberTheory.Langlands.Law.TupleAttain
public import OAI.NumberTheory.Langlands.NeutralSeed
public import OAI.NumberTheory.Langlands.Serre.AbelClosure

import OAI.NumberTheory.Langlands.NeutralSeed.SeedClosure
import OAI.NumberTheory.Langlands.Law.TreeClosure
import OAI.NumberTheory.Langlands.Law.ComparisonClosure
import OAI.NumberTheory.Langlands.Law.AttainClosure

/-! P4 mixing and attainment. -/

public section
namespace OAI.NumberTheory.Langlands.Law

variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]

theorem external_law_iff {C : Ac.{0}} (L : TLaw C A) :
    Realizable L ↔
      ∃ (I : Type) (U : UFrame I) (F : AF C (Step U A)),
        observe F (U.rankedDiag A) = L := by
  constructor
  · intro h
    obtain ⟨_,_,_,-,k⟩ := h.step
    exact ⟨_,_,_,k⟩
  · rintro ⟨_,_,F,rfl⟩
    exact step_realizable F

variable [QLinear A] [AllLengths A]
  {c : ℝ} (hc : 0 < c) {d₀} (s : NeutralSeed A c d₀)

include hc s

/-- `neutral:mixing`. -/
theorem mixing : Mixing A := by
  exact proveMixing (s.hasSeed hc)

/-- Comparison. -/
theorem stable_iff {C : Ac.{0}} (F G : AF C A) :
    StableIso F G ↔ own F = own G := by
  exact ⟨StableIso.own_eq, ComparisonAPI.compare (s.hasSeed hc)⟩

/-- `neutral:attain`. -/
theorem attainment [LengthComplete A] (rich : BatteryRich A)
    (Λ : Type) [Countable Λ] :
    TupleAttainment A Λ := by
  exact (AttainAPI.attains (s.hasSeed hc) rich).tuple

end OAI.NumberTheory.Langlands.Law

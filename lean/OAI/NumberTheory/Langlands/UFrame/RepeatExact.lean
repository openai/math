module

public import OAI.NumberTheory.Langlands.UFrame.Repeat
public import OAI.NumberTheory.Langlands.LocalExactTensor

/-! The repeating operation is local exact, strictly (no units needed). -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

open CategoryTheory.Langlands

open MeasureTheory
open scoped Ac

universe u v

variable {I : Type u} (U : UFrame I)
variable {C : Ac.{v}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
variable (μ : Measure (Eval C)) [IsProbabilityMeasure μ]
variable [Serre.Available.{max u v}]

theorem localExact_repeatMap : (U.repeatMap μ).LocalExact :=
  .of_map_tau (U.repeatMap_exact μ) fun _ _ => rfl

theorem fb_repeatMap (B : FB C) :
    (U.localExact_repeatMap μ).fb B =
      (U.repeating μ).zoom _ (U.repeat_zoomOK μ B) := rfl

theorem fb_repeatMap_map {A B : FB C} (f : Mor A B) :
    (U.localExact_repeatMap μ).fb.map f =
      (U.repeating μ).zoomMap (U.repeat_zoomOK μ A) (U.repeat_zoomOK μ B) (fun _ => f) :=
  rfl

variable [SemTensor C] [TailTensor C] [LocalLimitsKit.{u,v}]

theorem localTensor_repeatST : (U.repeatST μ).LocalTensor where
  toLocalExact := U.localExact_repeatMap μ
  unital := ⟨IsoA.refl _⟩

end OAI.NumberTheory.Langlands.UFrame

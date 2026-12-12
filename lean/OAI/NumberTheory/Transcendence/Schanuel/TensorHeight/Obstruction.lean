module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Height
public import OAI.NumberTheory.Transcendence.PeriodRelations.Score.Sectors

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor Tensor.Flat

/-- A tight conic profile with the height obstruction. -/
def HeightObstruction : Prop :=
  ∀ (K : Subfield ℂ) [NumberField K], Complex.I ∈ K →
    ∃ v : Profile, v.Tight ∧ PeriodRelations.Score.Conic v ∧ ThermalPrice.Height K v

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

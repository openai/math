module
public import OAI.NumberTheory.RankCircuits.Igneous.Rack
public import OAI.NumberTheory.RankCircuits.Grid.Index

/-! Canonical index data for Activation columns. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous

open NSA

instance : HIdx Col := ⟨★(inferInstance), ★(inferInstance)⟩

end OAI.NumberTheory.RankCircuits.Igneous

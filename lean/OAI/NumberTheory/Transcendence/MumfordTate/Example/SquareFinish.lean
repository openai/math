module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtArtin
public import OAI.NumberTheory.Transcendence.MumfordTate.Example.Square

/-!
# Concluding the example about two embeddings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Example

namespace Square

open Cell

theorem Statement.assemblyStep [ArtinKit] [Geo.Comparison] [EmptyNatural] : Statement := by
  apply statement_of_artin
  intro k _ _ _
  let r := artinFrames k (algebraMap ℚ ℂ)
  refine ⟨r, r.d.map (artinD k), rfl, ?_, ?_, fun p => etTransC_artin k p _⟩
  · intro j
    rw [Module.Basis.map_apply]
    exact artinPt_pullD ..
  · intro s j
    rw [Module.Basis.map_apply]
    exact artinFrames_period ..

end Square

end OAI.NumberTheory.Transcendence.MumfordTate.Example

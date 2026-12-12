module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.XMatch
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
public import OAI.NumberTheory.Transcendence.MixedTate.OneGeometric

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open Groups MumfordTate MixedTate

/-- Every 1-motivic system is geometric. -/
theorem MixedTate.OneGeometric.assemblyStep [ArchTheory] [MotiveMatch] : OneGeometric := by
  refine RSys.Pred.generate_le ?_ (archRule qbar).closed
  rintro n _ _ X ⟨M,h⟩
  obtain ⟨r,rfl⟩ := (MotiveMatch.one M X).mp h
  exact (archRule qbar).closed.dual (r.hsys_geometric fun x => x.property)

end OAI.NumberTheory.Transcendence

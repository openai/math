module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scenery

/-! # Comparing scales -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Theme
open Supply Filter
open scoped Topology

variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}

/-- Old marker, read at both scales: ratio of the unit values. -/
structure Records.Rate (x : S.Records) (r : V.Reindex U) (y : T.Records)
    (F : Face) (a : ℝ) : Prop where
  pos : 0 < a
  tendsto : Tendsto (fun j => (x.scale (r j)).unit (x.mark F (r j)) /
      (y.scale j).unit (x.mark F (r j))) V.f (𝓝 a)

end OAI.NumberTheory.Langlands.LatticeModifications.Theme

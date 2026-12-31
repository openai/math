module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Bath

/-!
# Local tuning hypotheses for velocity rules
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

variable {I : Type} {U : UFrame I} {R ι : Type} [CommRing R] [Finite ι]
  {b : Rig U R ι}

namespace Voice

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] (V : Voice b L)

/-- Marker reading hypotheses at a single box. -/
structure Tuned [Finite R] (r : ℝ) : Prop where
  dual : DualOK R
  rates : b.Rates r
  twins : V.Twins b.bath
  safe : V.Safe b.bath

def Hidden : Prop := V.out (b.hidden 1) + V.out (b.hidden (-1)) = 0

variable [DecidableEq ι]

structure Row (j : ι) (u : b.Sensor) : Prop where
  ok : V.ok (b.row j u)
  opp : V.out (b.row j u) + V.out (b.axis j (-1)) = 0

structure Column (j : ι) (q : b.Kick) : Prop where
  ok : V.ok (b.col j q)
  opp : V.out (b.axis j 1) + V.out (b.col j q) = 0

end Voice

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

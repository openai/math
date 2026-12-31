module

public import OAI.NumberTheory.Langlands.LatticeModifications.Degree
public import OAI.NumberTheory.Langlands.LatticeModifications.Synch

/-! # The terminal degree vector -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Tags.String

variable {n p : ℕ} {E : Type} {P : Profile n E} [Fact p.Prime]
  {K : Type} [NormedField K] [IsUltrametricDist K] [CharP K p] [PerfectRing K p]
  {D D' : Tags P (WittVector p (unitBall K)) (Witt.Frame p K)}

abbrev mood (x : D.String) : E → ℤ :=
  (x.lat (Fin.last _)).red.degreeAt

lemma Synch.mood {x : D.String} {y : D'.String} {t}
    (h : Synch t x y) (ht : 0 < t) :
    x.mood = y.mood := by
  unfold String.mood
  rw [(h.lat _).red ht]

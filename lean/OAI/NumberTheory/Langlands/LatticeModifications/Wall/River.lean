module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AngleLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Strand
public import OAI.NumberTheory.Langlands.AG.ChowFlat

/-! Orientations including time are strong. -/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

namespace Ground

variable (G : Ground) [ChowBM G.k] [Biv (Space G.k)] [Orientation G.k]
  [FlatAPI G.k] [MeadowLaw G]

lemma line_strong : G.lineOp.Strong (-1) := by
  have H := MeadowLaw.meadow Unit (G := G)
  simpa [lineOp,chartOp] using H.thenAs (BSmooth.iso G.lineMeadow.hom).strong
    (Subsingleton.elim .. : _ = toPt _)

lemma river_strong {X : Space G.k} {α : Op (toPt X)} {d}
    (h : α.Strong d) : (G.river α).Strong (-1 + d) :=
  G.line_strong.thenAs (h.base _) _

lemma stream_strong (ι : Type) [Fintype ι] :
    (G.stream ι).Strong (-1 + -(Fintype.card ι : ℤ)) :=
  G.river_strong (MeadowLaw.meadow _)

end Ground

namespace Shape

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [FlatAPI R.k] [Good (pt R.k)] [AngleLaw R] (S : Shape R) (l : ℕ) [NeZero l]

lemma strand_strong :
    (S.strand l).Strong (-1 + -(Fintype.card (S.Full l) : ℤ)) :=
  letI := AngleLaw.meadow (R := R)
  R.river_strong (AngleLaw.atlas S _)


lemma loom_strong :
    (S.loomOp l).Strong (-1 + -(Fintype.card (S.Full l) : ℤ)) := by
  let := AngleLaw.meadow (R := R)
  rw [card_full, ← card_rung, Nat.cast_add, neg_add, ← add_assoc]
  exact (R.stream_strong _).thenAs ((MeadowLaw.meadow _).base _) _

end Shape

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

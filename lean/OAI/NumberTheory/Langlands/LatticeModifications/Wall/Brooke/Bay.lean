module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valid
public import OAI.NumberTheory.Langlands.AG.API

/-!
# Lightweight raw geometry for Brooke proofs
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

namespace Brooke

class Bay (R : Roster) : Prop where
  generic : IsOpen R.generic
  line : PerfectQP R.line
  raw (S : Shape R) (l : ℕ) [NeZero l] : PerfectQP (S.atlas l)

namespace Bay

variable {R : Roster} [Bay R]

lemma strand (S : Shape R) (l : ℕ) [NeZero l] [ChartedAPI R.k] :
    PerfectQP (R.line ×ₛ S.atlas l) := by
  have hp : PerfectQP (pt R.k) := .pt R.p
  exact (Bay.line.rep hp.charted _) (prod.isPullback ..) (Bay.raw S l)

end Bay
end Brooke
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

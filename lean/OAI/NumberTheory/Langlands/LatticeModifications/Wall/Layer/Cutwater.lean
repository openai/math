module

import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.Drain
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Bay
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Broad
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tar

/-!
# Small conveniences for plain layers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

namespace Layer

variable {R : Roster} [Brooke.Bay R] [ChartedAPI R.k]

lemma plain_pqp (S : Shape R) (m : ℕ) : PerfectQP (plain S m).space := by
  refine PerfectQP.prod Brooke.Bay.line ?_
  by_cases h : m = 0
  · subst m
    have := S.atlas_zero_iso
    exact (PerfectQP.pt R.p).openImm (.of_isIso (toPt (S.atlas 0)))
  · have : NeZero m := ⟨h⟩
    exact Brooke.Bay.raw S m

lemma water_valid (S : Shape R) (m : ℕ) : (plain S m).Valid where
  charted := (plain_pqp ..).charted
  etale _ _ h := h.etale
  iso := IsoAbove.of_isIso (𝟙 _) _

omit [Brooke.Bay R] [ChartedAPI R.k] in
lemma water_affine (S : Shape R) (m : ℕ) : IsAffine (plain S m).space :=
  ((R.isAffine_line.affine .pt _).base (prod.isPullback ..)).isAffine (S.atlas_affine m)

end Layer

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reel
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Voucher

/-!
# Reel legend
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set _root_.CategoryTheory AG Space Mint

/-- Input in the bounded marked piece. Uses the *total* bivariant module,
not a single degree. -/
abbrev Shape.Scroll {R : Roster} (S : Shape R) [BM (Space R.k)] [Biv (Space R.k)]
    (i : R.I) (a : ℕ) :=
  Op (bounded R.p R.k R.σ (S.profile i).word a).toPt

/-- Universal-in-the-test EO-class produced from the input, before any
grading or charges; on the palette of the branch on the special side.
This file only fixes notation and linearity. -/
class ReelLegend (R : Roster) [ReelBase R] [ChowBM R.k] [Biv (Space R.k)] where
  legend {S : Shape R} {a : ℕ} {q : Eon} (h : q.Valid S a) (i : R.I)
      (e : (S.profile i).Aux → ℕ) :
    S.Scroll i a →ₗ[ℚ] (h.node i Unit).E

variable {R : Roster} [ReelBase R] [ChowBM R.k] [Biv (Space R.k)] [ReelLegend R]

def Eon.Valid.legend {S : Shape R} {a : ℕ} {q : Eon} (h : q.Valid S a)
    (i : R.I) (e : (S.profile i).Aux → ℕ) :
    S.Scroll i a →ₗ[ℚ] (h.node i Unit).E :=
  ReelLegend.legend h i e

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Fair
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.RootRate
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Landing

/-! # Calibrated sampler budget -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type} {D : Setting R}
         [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)]
         [ChartChow R.k] [NeZero O.level]

/-- Integrated charge, with matching root calibration.
Integer grade arguments are flexible for ease of consumption. -/
def taxes (Y : Deck O σ) (r : Reading D O) (d : ℕ)
    (s : Y.special.gd.Pixel) (L : s.gd.lineR) : Tolls D.plaques :=
  fun wt I => ∃ (μ : Cup.Degree O.spAct.gd (S.overhead O.level))
    (n : ℤ) (z : ECy s.space n),
    n = S.overhead O.level + d ∧ RootRate r wt μ ∧ Y.Wet s z ∧
    I = μ.cup.app s.gd (s.inc ≫ Y.special.map) (List.replicate d L) z

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling

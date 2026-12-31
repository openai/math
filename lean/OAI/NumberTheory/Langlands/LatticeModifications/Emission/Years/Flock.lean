module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.RowSet
public import OAI.NumberTheory.Langlands.LatticeModifications.Backlit

/-! Input for flat EP -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years

open _root_.Filter

open Teller Supply Wall PIT

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I L : Type} {S : Theme I} {U : UFrame I} {W : UFrame L}
    {H : L → Type} {Z : ∀ i, UFrame (H i)}
    {x : Years K S} {π : (W.bind Z).Reindex U}
    {F : Face} {m : S.Records} {R : Roster} {S' : Wall.Shape R}
    {Q : Counter S' F}

/-- Almost all rows are backlit, with vanishing visibility cost. -/
def Flock (x : Years K S) (π : (W.bind Z).Reindex U) (F : Face) (m : S.Records)
    (Q : Counter S' F)
    (P : ∀ i, (x.scenes π F m i).Passbook Q.dir) :=
  ∃ n : ℕ, ∃ δ : L → ℝ, Tendsto δ W.f (nhds 0) ∧
    ∀ᶠ i in W.f, (x.rowYears π i).Backlit (Z i) (rowRec π m i) Q n (δ i) (P i)

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years

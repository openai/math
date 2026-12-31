module

public import OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Law
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Album
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Flock

/-!
# Recovery at actual narrow-window passbooks

We have a family `P` of paid passbooks at rows of bare sampling.
Each is the actual passbook of a backlit teller; collectively matures
as width→∞.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years

open Supply _root_.Filter Wall Recovery

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I L : Type} {S : Theme I} {U : UFrame I} {W : UFrame L}
    {H : L → Type} {Z : ∀ i, UFrame (H i)}
    (x : Years K S) (π : (W.bind Z).Reindex U) (F : Face) (m : S.Records)
    {R : Roster} {S' : Wall.Shape R}
    (Q : Counter S' F)

/-- `Flock` at budget d. -/
def Flying (P : ∀ i, (x.scenes π F m i).Passbook Q.dir) (d : ℕ) :=
  ∃ δ : L → ℝ, Tendsto δ W.f (nhds 0) ∧
    ∀ᶠ i in W.f, (x.rowYears π i).Backlit (Z i) (rowRec π m i) Q d (δ i) (P i)

abbrev bundle (P : ∀ i, (x.scenes π F m i).Passbook Q.dir) (c : Seal.Mode) :
    Bundle W Q :=
  ⟨_, c, P⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Showtime
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Loud

/-! # Availability of PP profiles -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open scoped Ac

open _root_.CategoryTheory Recording

variable {R : Route} {h : Colors (R.X 0)} {P : Partner (R.X 0) R.f}
variable {E : R.LastEdge} {F : Film E P h}
variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D]


variable {U V : (R.X 1).Act} {N : (R.X 0).Act}
variable {K J : Type} [Fintype K] [Fintype J]

open Filter

structure Stereo (O : Ore E) (F : Film E P h) (tags : ℕ → Tags E.S) (clock : ℕ → ℕ)
    (p : ℝ) : Prop extends Loud F p where
  exactS : TriCat.Exact E.S
  res : Resolves O R.f (R.carry 1)
  cam : Cameras O F tags clock
  positive : 0 < lengthR R F.B

/-- Availability of the sensor budget only depends on the portable family. -/
def Offers (F : Film E P h) (tags : ℕ → Tags E.S) (clock : ℕ → ℕ)
    (B : Set (R.X 1).Act) (masks : Finset (Mask E)) (n : ℕ) (ε : ℝ) : Prop :=
  ∃ p : ℝ, 0 ≤ p ∧
    ∀ᶠ t in atTop, ∀ U ∈ B, Live F (𝟙 (E.S.obj U)) (accepts masks (tags t))
      (bits (clock t)) n p ε

def Sources (O : Ore E) (F : Film E P h) (B : Set (R.X 1).Act) (δ : ℝ) : Prop :=
  ∃ (masks : Finset (Mask E)) (p : ℝ), (masks : Set _) ⊆ O.masks ∧ 0 ≤ p ∧
    ∀ V ∈ B, Rich F V masks p δ

end OAI.NumberTheory.Langlands.LatticeModifications.Replay

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Radio
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Append

/-! # PP test budget after playing and realizing -/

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


open Circuit

/-- Layout available at one target and its tail c,
uniform over note requests and even over realizations. -/
def Live (F : Film E P h) (c : E.S.obj U ⟶ N)
    (asks : Mask E → Prop) (k n : ℕ) (p ε : ℝ) : Prop :=
  ∃ M : Layout F.B,
    M.Valid k ∧ lengthR R M.D ≤ p ∧
    ∀ {D : Ac.{0}} [Tensor D] [Abel D] [Measured D] [Flex D]
      (r : Receiver F D) {K : Type} [Fintype K] (a : K → Note E U),
      Fintype.card K ≤ n → (∀ i, asks (a i).m) →
        Heard (M.map r.d) (r.tail a c) p ε

/-- Lower bound on access via incoming notes. -/
def Rich (F : Film E P h) (U : (R.X 1).Act)
    (masks : Finset (Mask E)) (p δ : ℝ) : Prop :=
  ∃ a : masks → Note E U, (∀ i, (a i).m = i) ∧
    ∀ {D : Ac.{0}} [Tensor D] [Abel D] [Measured D] [Flex D]
      (r : Receiver F D),
      (∑ i, len D (r.lhs (a i).A)) ≤ p ∧ r.Full a δ

def accepts (masks : Finset (Mask E)) (t : Tags E.S) (m : Mask E) : Prop :=
  m ∈ masks ∨ Tests t m

end OAI.NumberTheory.Langlands.LatticeModifications.Replay

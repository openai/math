module

public import OAI.NumberTheory.Langlands.Cabinet
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Cell
public import OAI.NumberTheory.Langlands.AR.Ladder

/-!
# Basket on a ladder row

Passive cabinet and cell for a padded alphabet.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open ArithmeticGeometry.Langlands.Adic

variable {I Ω Ξ : Type} {n : I → ℝ}
  [EN.Env] [Finite Ω] [Nonempty Ω]

structure Basket (Z : AR.Ladder n (Ω × Ξ)) (x : (Z.R 0).C)
    (v : I) (p : ℕ) [Fact p.Prime] (δ : ℝ) where
  cab : Cabinet Ω p δ
  cell : Cell (Z.step 0) (Z.clock 1) v x cab.signals

variable {p : ℕ} [Fact p.Prime] {δ : ℝ}
  {Z : AR.Ladder n (Ω × Ξ)} {x : (Z.R 0).C} {v : I}

def Basket.Carries {G : Type} (b : Basket Z x v p δ)
    (r : Slate G (Probe Ω (p := p))) (s : Shot r.q)
    (P : CellFlow (Z.step 0) v x r s → Prop) : Prop :=
  ∃ F, b.cell.Mail b.cab.bank r s F ∧ P F

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight

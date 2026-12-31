module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.Quotes
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
public import OAI.NumberTheory.Langlands.ChargePull

/-!
# Charges bounded through a price
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
open DG CategoryTheory

variable {ι κ : Type} {L : Lab ι} {M : Lab κ} (A : Venue L)

/-- Bounds a charge through the price `z` (possibly a degenerate price). -/
def Funds (z : ι → ℂ) (k : ℝ) (q : A.C.Obj → ℂ) : Prop :=
  ∀ X, ‖q X‖ ≤ k * (A.P.fare z X).m

/-- Charge bounded at a price. -/
structure Through (z : ι → ℂ) (q : A.C.Obj → ℂ) : Prop where
  isCharge : IsCharge (C := A.C.triCat) q
  bound : ∃ k, A.Funds z k q

variable {A} {B : Venue M} {z : ι → ℂ} {w : κ → ℂ} {q : B.C.Obj → ℂ} {k r : ℝ}
    {F : A.C ⟶ B.C}

theorem Funds.through (h : B.Funds w k q) (c : IsCharge (C := B.C.triCat) q) :
    B.Through w q :=
  ⟨c, k, h⟩

theorem Funds.pull_quotes (h : B.Funds w k q) (f : A.P.Quotes B.P F.h.obj z w r) :
    A.Funds z (k * r) (F.pull q) :=
  fun _ => (h _).trans_eq (by rw [f.mass, mul_assoc])

theorem Through.pull_quotes (h : B.Through w q) (f : A.P.Quotes B.P F.h.obj z w r) :
    A.Through z (F.pull q) := by
  obtain ⟨k, b⟩ := h.bound
  exact ⟨h.isCharge.pull F, _, b.pull_quotes f⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

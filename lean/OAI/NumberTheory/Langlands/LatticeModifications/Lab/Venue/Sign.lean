module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

/-!
# Comparing a charge to an Euler functional on marked pieces
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

open CategoryTheory DG Collapse

abbrev Writer (ι : Type) := MvPolynomial ι ℂ →ₗ[ℂ] ℂ

variable {ι : Type} {L : Lab ι}
    (V : Venue L) (m : Mark V.C) (a : Writer ι) (q : V.C.Obj → ℂ)

/-- Charge formula on objects where a given mark vanishes. -/
def Sign : Prop := ∀ X, m.arrow X = 0 → q X = a (V.P.χ X)

/-- Charge formula on objects where a doubled mark vanishes. -/
def Ink : Prop := ∀ X, m.arrow X ≫ m.arrow (m.obj X) = 0 → q X = a (V.P.χ X)

open CategoryTheory.Limits in
theorem Ink.sign {V m a q} (h : Ink (L := L) V m a q) : V.Sign m a q :=
  fun _ e => h _ (by rw [e, zero_comp])

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

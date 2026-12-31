module

public import OAI.NumberTheory.Langlands.LatticeModifications.BP.Path
public import OAI.NumberTheory.Langlands.LatticeModifications.TenderFunds
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Sign

/-!
# Score on bare scenes from a paid office

A bare-world charge is witnessed by an auxiliary charge satisfying a
specification: prescribed Euler reading either exactly or for yaw changes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.BP

open CategoryTheory DG Lab
open Venue (Writer)
variable {ι κ : Type} {L : Lab ι} {M : Lab κ} {A : Scene L}

structure Spec (κ : Type) where
  exact : Prop
  writer : Writer κ

structure Accurate (V : Venue M) (twins : V.C.Obj → V.C.Obj → Prop)
    (q : V.C.Obj → ℂ) (s : Spec κ) : Prop where
  prescribed : s.exact → ∀ x, q x = s.writer (V.P.χ x)
  change (x y) : twins x y →
    q x - s.writer (V.P.χ x) = q y - s.writer (V.P.χ y)

variable (m : Seal.Mode) (p : Route ι κ) (X : Gadget A M)

/-- A charge on the bare scene witnessed by a specified charge on the paid
venue with a budget *through* the bare cylinder. -/
def Score (r : Spec κ) (k : ℝ) (wage : (A.sec m).C.Obj → ℂ) : Prop :=
  ∃ q, IsCharge (C := X.V.C.triCat) q ∧
    X.V.Funds (p L.base) k q ∧ A.Tender m X.V p X.g q wage ∧
    Accurate X.V X.twins q r

end OAI.NumberTheory.Langlands.LatticeModifications.BP

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.SameBall
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Salary

/-! # Centered interpolation through a fixed-depth fit -/

@[expose] public section

noncomputable section
open Set Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}

variable {Λ : Type*} [Lattice Λ] [Ranked Λ] [BT Λ]

/-- Chord in return depth at fixed contact depth. -/
def Centered {s : Spire l} (D : Duty s.Pair (Worth.Mask S) Λ) : Prop :=
  ∀ (side : Bool) (c) (t : ℝ), 0 < t → ∀ (Z : Set s.q.Pair) (F : ℝ), F ≤ 0 →
    Chord (fun h ↦ D.box (fun _ => 0)
      (Salary.pick s side ⁻¹' {x | ∃ z ∈ Z, SameBall s.q x z h}) F c t)

end OAI.NumberTheory.Langlands.LatticeModifications.Gold

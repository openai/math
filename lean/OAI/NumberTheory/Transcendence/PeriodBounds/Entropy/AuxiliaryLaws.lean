module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Calculus

/-!
# Backings for the §D vocabulary

-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Arena

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped Alphabet unitInterval NNReal

structure Surface : Prop where
  coherence : Coherent Type
  defect_eq [Digit] {A : Arena} {X Y : Type} [AddCommGroup Y] (f : X → Y) (x : A X) (y : A Y) :
    defect f x y =
      entropy (x ⊠ y) (fun p => p.2 - f p.1) - entropy (x ⊠ y) Prod.snd
  cold [Digit] {A : Arena} {X : Type} [Alphabet X] [AddCommGroup X] (l : ℝ) (x : A X) :
    Lower l x ↔
      run (shear id).symm (x ⊠ A.anchor X l) = x ⊠ A.anchor X l
  hot [Digit] {A : Arena} {X : Type} [Alphabet X] [AddCommGroup X] (u : ℝ) (x : A X) :
    Upper u x ↔
      run (shear id).symm (A.anchor X u ⊠ x) = A.anchor X u ⊠ x
  tensor_eq [Digit] {A : Arena} {X Y : Type} (x x' : A X) (y y' : A Y) :
    x ⊠ y = x' ⊠ y' ↔ x = x' ∧ y = y'
  split [Digit] {A : Arena} {X Y : Type} (x : A (X × Y)) (y : A X) (z : A Y) :
    dist x (splitState x) ≤ dist x (y ⊠ z) ∧
    (dist x (y ⊠ z) ≤ dist x (splitState x) → y ⊠ z = splitState x)

end OAI.NumberTheory.Transcendence.PeriodBounds.Arena

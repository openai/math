module

public import OAI.NumberTheory.RankCircuits.Spectrum.Action
public import OAI.NumberTheory.RankCircuits.Leaf.RV

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Scene

open Leaf Spectrum
open scoped RealInnerProductSpace

/-- Positive and negative (complementary) rays for readings of a uniform packet. -/
structure Entropy (S : Scene) (P : Type) [Finite P] [Nonempty P] where
  Z {A : Type} (X : P → A) : S.Y
  M {A : Type} (X : P → A) : S.Y
  Z_same {A B : Type} {X : P → A} {Y : P → B} : Same X Y → Z X = Z Y
  M_same {A B : Type} {X : P → A} {Y : P → B} : Same X Y → M X = M Y
  nested {A B : Type} {X : P → A} {Y : P → B} : Factors X Y →
    ∃ (F : Frame S) (x y b : F.E),
      F.apt.y x = Z X ∧ F.apt.y y = Z Y ∧ F.apt.y b = M Y ∧
      ‖x‖ ^ 2 = H X ∧ ‖y‖ ^ 2 = H Y ∧ ‖b‖ ^ 2 = H (@id P) - H Y ∧
      ⟪x, y⟫ = H X ∧ ⟪x, b⟫ = 0
  indep {A B : Type} {X : P → A} {Y : P → B} : Indep X Y →
    ∃ (F : Frame S) (x y : F.E),
      F.apt.y x = Z X ∧ F.apt.y y = Z Y ∧
      ‖x‖ ^ 2 = H X ∧ ‖y‖ ^ 2 = H Y ∧ ⟪x, y⟫ = 0 ∧
      F.apt.y (x+y) = Z (fun p => (X p,Y p)) ∧
      (Function.Injective (fun p => (X p,Y p)) → F.apt.y (-x) = M Y)
  family {I : Type} [Finite I] {A : I → Type} {X : ∀ i, P → A i} : Mutual X →
    ∃ (F : Frame S) (x : I → F.E),
      (∀ i, F.apt.y (x i) = Z (X i)) ∧
      (∀ i, ‖x i‖ ^ 2 = H (X i)) ∧
      (∀ i j, i ≠ j → ⟪x i, x j⟫ = 0) ∧
      ∀ s : Finset I, F.apt.y (∑ i ∈ s, x i) = Z (join X s)

end OAI.NumberTheory.RankCircuits.Scene

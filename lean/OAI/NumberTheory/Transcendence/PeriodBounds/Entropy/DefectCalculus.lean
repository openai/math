module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Calculus
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Bundle
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Disk

/-!
# Defect (§D.3) and its calculus

-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Arena

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped Alphabet unitInterval NNReal

structure Difference : Prop where
  laws [Digit] : DefectLaw
  subharmonic [Digit] {A : Arena} {X Y : Type} [AddCommGroup Y] (f : X → Y)
    {p : ℂ → A X} {q : ℂ → A Y} {s : Set ℂ} (hp : WHolo p s) (hq : WHolo q s) :
    OAI.Analysis.Harmonic.Subharmonic (fun z => defect f (p z) (q z)) s
  target [Digit] {A : Arena} {X Y : Type} (x : A X) (y : A Y) :
    entropy (x ⊠ y) Prod.snd = - A.length y
  opposite {X : Type} [AddCommGroup X] (p q : X × X) :
    p.1 - p.2 = q.1 - q.2 ↔ p.2 - p.1 = q.2 - q.1
  vanish [Digit] {A : Arena} {X : Type} [AddCommGroup X] {x y : A X} (h : D y x = 0) :
    A.length y ≤ A.length x
  caution [Digit] (A : Arena) :
    ∃ (X : Type) (_ : AddCommGroup X) (_ : Alphabet X) (x y : A X) (f : X →+ X),
      defect f x y = 0 ∧ A.length x < A.length y
  column [Digit] {A : Arena} {X J : Type} [Fintype J] {Y : J → Type} [∀ j, AddCommGroup (Y j)]
    (f : X → ∀ j, Y j) (x : A X) (y : ∀ j, A (Y j)) :
    defect f x (packPi y) ≤ ∑ j, defect (fun p => f p j) x (y j)
  row [Digit] {A : Arena} {J : Type} [Fintype J] [DecidableEq J]
    {X : J → Type} [∀ j, AddCommGroup (X j)] {Y : Type} [AddCommGroup Y]
    (f : (∀ j, X j) →+ Y) (x : ∀ j, A (X j)) (y : A Y) :
    defect f (packPi x) y ≤ ∑ j, defect (fun p => f (Pi.single j p)) (x j) y

end OAI.NumberTheory.Transcendence.PeriodBounds.Arena

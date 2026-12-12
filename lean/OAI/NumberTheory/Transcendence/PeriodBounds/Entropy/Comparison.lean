module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Calculus
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Flags

/-!
# Comparator

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Arena

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped Alphabet unitInterval NNReal

def forkChart (X : Type) [AddCommGroup X] : SplitSequence (X × X) X X :=
  SplitSequence.pointed GoodChart.diff

section
variable [Digit] {A : Arena} {X : Type} [AddCommGroup X]

structure ComparisonIdentities (U : SplitSequence (X × X) X X) (x y : A X) : Prop where
  lengths :
    A.length (gradeQ U.e (x ⊠ y)) = A.length x - D x y ∧
    A.length (gradeK U.e (x ⊠ y)) = A.length y + D x y
  capped (l u l' u' : ℝ) (hx : Caps l u x) (hy : Caps l' u' y) :
    Caps (min l l') (min u u') (gradeQ U.e (x ⊠ y)) ∧
    Caps (max l l') (max u u') (gradeK U.e (x ⊠ y))
  lower (l l' : ℝ) (hx : Lower l x) (hy : Lower l' y) :
    Lower (max l l') (gradeK U.e (x ⊠ y))

structure ChartComparison (U : SplitSequence (X × X) X X) (A : Arena) : Prop where
  general (x y : A X) : ComparisonIdentities U x y
  anchors [Alphabet X] (s t : ℝ) :
    let z := A.anchor X s ⊠ A.anchor X t
    A.length (gradeQ U.e z) = min s t * width X ∧
    A.length (gradeK U.e z) = max s t * width X

end

structure DifferenceComparison : Prop where
  formula {X : Type} [AddCommGroup X] :
    (∀ v, (forkChart X).p v = v.1 - v.2) ∧
    (∀ a, (forkChart X).i a = (a,a))
  compare [Digit] {X : Type} [AddCommGroup X] (U : SplitSequence (X × X) X X)
    (hp : U.p = (forkChart X).p) (hi : U.i = (forkChart X).i) (A : Arena) :
    ChartComparison U A
  upper [Digit] {X : Type} [AddCommGroup X] {A : Arena}
    (x y : A X) (u u' : ℝ) (hx : Upper u x) (hy : Upper u' y) :
    Upper (min u u') (lowOut x y)

end OAI.NumberTheory.Transcendence.PeriodBounds.Arena

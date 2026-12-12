module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Calculus
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Flags

/-!
# Exact flags

-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Arena

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped Alphabet unitInterval NNReal

section

variable [Digit] {A : Arena} {X Q K Y R L : Type} [AddCommGroup X]
  [AddCommGroup Q] [AddCommGroup K] [AddCommGroup Y] [AddCommGroup R] [AddCommGroup L]

structure LoweringFlags (U : SplitSequence X Q K) (x : A X) : Prop where
  read :
    A.length (gradeQ U.e x) = -entropy x U.p ∧
    A.length (gradeK U.e x) = A.length x + entropy x U.p
  inherit_caps (l u : ℝ) (hx : Caps l u x) :
    Caps l u (gradeQ U.e x) ∧ Caps l u (gradeK U.e x)
  same (l u : ℝ) (hx : Caps l u x)
      (U' : SplitSequence X Q K) (hi : U.i = U'.i) (hp : U.p = U'.p) :
    gradeQ U.e x = gradeQ U'.e x ∧ gradeK U.e x = gradeK U'.e x

structure LoweringMaps (U : SplitSequence X Q K) (V : SplitSequence Y R L)
    (x : A X) (l u : ℝ) : Prop where
  via_iso (f : X ≃+ Y) (q : Q ≃+ R) (k : K ≃+ L) (m : U.Map V f q k) :
    gradeQ V.e (run f.toEquiv x) = run q.toEquiv (gradeQ U.e x) ∧
    gradeK V.e (run f.toEquiv x) = run k.toEquiv (gradeK U.e x)

  via_shear (f : X →+ Y) (q : Q →+ R) (k : K →+ L) (m : U.Map V f q k)
      (y : A Y) (hy : Caps l u y) :
    let w := run (shear f) (x ⊠ y)
    Caps l u w ∧
    gradeQ (U.zip V).e w = run (shear q) (gradeQ U.e x ⊠ gradeQ V.e y) ∧
    gradeK (U.zip V).e w = run (shear k) (gradeK U.e x ⊠ gradeK V.e y)
  grading (f : X →+ Y) (q : Q →+ R) (k : K →+ L) (m : U.Map V f q k)
      (y : A Y) (hy : Caps l u y) :
    defect q (gradeQ U.e x) (gradeQ V.e y) +
        defect k (gradeK U.e x) (gradeK V.e y) ≤ defect f x y ∧
    displacement q (gradeQ U.e x) (gradeQ V.e y) ^ 2 +
        displacement k (gradeK U.e x) (gradeK V.e y) ^ 2 ≤ displacement f x y ^ 2

end

/-- §D6 claim for the factors actual grading gives to any section. -/
structure Halo : Prop where
  self [Digit] {A : Arena} {X Q K : Type} [AddCommGroup X]
      [AddCommGroup Q] [AddCommGroup K] (U : SplitSequence X Q K) (x : A X) : LoweringFlags U x
  maps [Digit] {A : Arena} {X Q K Y R L : Type} [AddCommGroup X]
      [AddCommGroup Q] [AddCommGroup K] [AddCommGroup Y] [AddCommGroup R] [AddCommGroup L]
      (U : SplitSequence X Q K) (V : SplitSequence Y R L) (x : A X)
      (l u : ℝ) (hx : Caps l u x) : LoweringMaps U V x l u

end OAI.NumberTheory.Transcendence.PeriodBounds.Arena

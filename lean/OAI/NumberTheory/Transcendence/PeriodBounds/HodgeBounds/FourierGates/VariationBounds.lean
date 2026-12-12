module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ActualArrays

/-!
# Variation with size bounds along the ultrafilter

Supplements `ClothLaw`:

* When permitting size bounds along the ultrafilter
  (rather than uniformly), can even allow length budgets only there.
* All the same assertions. In particular, construction via
  direct sums of approximating arrays. Budgets on the
  whole approximating array along the ultrafilter.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open OAI.NumberTheory.Transcendence.Schanuel Presentation Batch ShiftedLattice TensorArrays Circuit Pitch.Stock

variable {ι : Type} {F : Pod ι}

def Loose (F : Pod ι) (A : Reg ι) := F.b.Polyn (fun i => Fintype.card (A i))

variable [OperatorBounds]

structure LooseArrayLaws (A X : Safe F.C.mood) : Prop where
  actual (p : Notes A X) (hp : SmallNotes p)
      (ht : Admissible (A ◇ X) p.stack)
      (x : Index A.toReg → Hall F.C X)
      (hx : ∀ j, Models (p.diagonal j) (x j))
      (hM : (∃ M, ∀ j, dist (hallO _ _) (x j) ≤ M) ∨ ∃ y, Models p.stack y) :
    ∃ y, Models p.stack y ∧ StageSpool A x y
  stacksSmall (p : Notes A X) (hp : SmallNotes p) :
    ∀ i, (p.stack i).clay.Thin
  unique {p} {x x' : Hall F.C X} : Models p x → Models p x' → x = x'
  admit {p} : Fund X p → Admissible X p
  dense : DenseRange (OldUnits.x (X := X))
  tunes (t : Tune A X) :
    SmallNotes t.play ∧
    Admissible (A ◇ X) t.play.stack ∧
    (∀ j, Fund X (t.play.diagonal j) ∧ Models (t.play.diagonal j) (t.note j)) ∧
    ∃ y, Models t.play.stack y ∧ StageSpool A t.note y

universe u v

def LooseSums : Prop :=
  ∀ {ι : Type} [OperatorBounds] {F : Pod ι} (A : Safe F.C.mood), Loose F A →
    Cheap F.W.toPace A ∧
    (∀ X, LooseArrayLaws A X) ∧
    (∀ [Stabilize.{1,1}] {c : Pitch F}
      (s : c.Stock) (X : Safe F.C.mood),
      ((Set.univ : Set s.Tray).Nonempty ∧ DirectedOn (· ≤ ·) (Set.univ : Set s.Tray)) ∧
      (∀ (t : s.Tray) {x} {g}, StageSpool (X := X ◇ t.reg) A x g →
        ArrayOf A (fun j => s.place t (x j)) (s.bends t g)) ∧
      (∀ x, x ∈ span (s := s) Set.univ X) ∧
      ∀ {K : Type u} [MetricSpace K] [CompactSpace K] (z : ∀ i, A i → K)
        (f : K → s.P X), Continuous f →
        ∀ y, ArrayOf A (pick F.b.U A z f) y →
        PresentationExtension.{u,v} s A X z f y)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

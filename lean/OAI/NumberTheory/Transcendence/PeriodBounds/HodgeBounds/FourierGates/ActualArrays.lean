module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.AmplifiedSubspace
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Uniform
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Charge

/-!
# Actual presentation arrays

*Arithmetic estimates* §12. Supplements `Comparisons`: identifies the array operation
for continuous families as the unique extension of direct sums
of presentations, and includes the assertion on distances to given
presentation arrays (Order etc. via `Comparisons`).

Working in **small**, as throughout this section; so actual
presentations here are small presentations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open OAI.NumberTheory.Transcendence.Schanuel Presentation Batch ShiftedLattice TensorArrays Circuit

variable {ι : Type} {F : Pod ι}
variable {A X : Safe F.C.mood}

universe u v
open Filter Topology

/-- Polynomial at all indices. -/
def Brief (F : Pod ι) (A : Reg ι) : Prop :=
  ∃ M : ℝ, ∃ k : ℕ, 1 ≤ M ∧ ∀ i, A.dim i ≤ M * (max 1 (F.b.step i)⁻¹)^k

/-- The direct sum of an array of presentations. -/
abbrev strip {I X : Type} [Fintype I] (p : I → Tablet X) :
    Tablet (I × X) :=
  (Tablet.sigma p).reindex (Equiv.sigmaEquivProd I X)

/-- The presentations. -/
abbrev Notes (A : Safe F.C.mood) (X : Safe F.C.mood) :=
  ∀ i, A i → Tablet (X i)

abbrev Notes.diagonal (p : Notes A X) (j : Index A.toReg) :=
  fun i => p i (j i)

abbrev Notes.stack (p : Notes A X) : ∀ i, Tablet ((A ◇ X) i) :=
  fun i => strip (p i)

abbrev SmallNotes (p : Notes A X) := ∀ i k, (p i k).clay.Thin

abbrev Admissible (X : Safe F.C.mood) := TensorArrays.Tray F.C.mood X.bulk X.toFrame
abbrev Fund (X : Safe F.C.mood) := Funded F.C.mood X.bulk X.toFrame

variable [OperatorBounds]

/-- A family of presentations represents a point. -/
def Models (p : ∀ i, Tablet (X i)) (x : Hall F.C X) : Prop :=
  ∃ t : Admissible X p, t.lat F.C = x.val

structure OldUnits (X : Safe F.C.mood) where
  p : ∀ i, Tablet (X i)
  x : Hall F.C X
  models : Models p x
  thin : ∀ i, (p i).clay.Thin
  fund : Fund X p

/-- A finite list of presentations, placed in a direct sum according to menu. -/
structure Tune (A X : Safe F.C.mood) where
  count : ℕ
  ink : Fin count → OldUnits X
  menu : ∀ i, A i → Fin count

abbrev Tune.play (t : Tune A X) : Notes A X :=
  fun i k => (t.ink (t.menu i k)).p i

abbrev Tune.note (t : Tune A X) : Index A.toReg → Hall F.C X :=
  pick F.b.U A t.menu (fun m => (t.ink m).x)

/-- Representability by arbitrary actual arrays; no restriction on menus. -/
structure ActualArrayLaws (A X : Safe F.C.mood) : Prop where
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
    Fund (A ◇ X) t.play.stack ∧
    (∀ j, Fund X (t.play.diagonal j) ∧ Models (t.play.diagonal j) (t.note j)) ∧
    ∃ y, Models t.play.stack y ∧ StageSpool A t.note y

open Pitch.Stock
variable [Stabilize.{1,1}] {c : Pitch F}

structure PresentationExtension (s : c.Stock) (A X : Safe F.C.mood)
    {K : Type u} [MetricSpace K] (z : ∀ i, A i → K)
    (f : K → s.P X) (y : s.P (A ◇ X)) : Prop where
  approximate (T : Set s.Tray) (hn : T.Nonempty) (hd : DirectedOn (· ≤ ·) T)
      (hs : ∀ x, f x ∈ span T X) {ε : ℝ} (hε : 0 < ε) :
    ∃ r ∈ T, ∃ t : Tune A (X ◇ r.reg),
      (∀ i k, dist (f (z i k)) (s.place r (t.ink (t.menu i k)).x) ≤ ε) ∧
      ∃ w, Models t.play.stack w ∧ StageSpool A t.note w ∧ dist y (s.bends r w) ≤ ε
  clause2 (r : s.Tray) (p : Notes A (X ◇ r.reg)) (hp : SmallNotes p)
      (ht : Admissible (A ◇ X ◇ r.reg) p.stack)
      (x : Index A.toReg → Hall F.C (X ◇ r.reg))
      (hx : ∀ j, Models (p.diagonal j) (x j))
      (h : ℝ) (hd : ∀ j, dist (s.place r (x j)) (pick F.b.U A z f j) ≤ h) :
    ∃ w, Models p.stack w ∧
      ArrayOf A (fun j => s.place r (x j)) (s.bends r w) ∧ dist (s.bends r w) y ≤ h
  pick_lim (j : Index A.toReg) :
    Tendsto (fun i => f (z i (j i))) F.b.U (𝓝 (pick F.b.U A z f j))
  pairwise {L : Type v} [MetricSpace L] [CompactSpace L]
      (z' : ∀ i, A i → L) (g : L → s.P X) (hg : Continuous g)
      {y'} (hy' : ArrayOf A (pick F.b.U A z' g) y') :
    Tendsto (fun i => (∑ j, dist (f (z i j)) (g (z' i j)) ^ 2) / A.dim i)
      F.b.U (𝓝 (dist y y' ^ 2))
  approximants (r : s.Tray) (t : Tune A (X ◇ r.reg))
      (h : ℝ) (hd : ∀ i k, dist (f (z i k)) (s.place r (t.ink (t.menu i k)).x) ≤ h)
      {w} (hw : StageSpool A t.note w) :
    dist y (s.bends r w) ≤ h
  clause2_solo (p : Notes A X) (hp : SmallNotes p)
      (ht : Admissible (A ◇ X) p.stack)
      (x : Index A.toReg → Hall F.C X)
      (hx : ∀ j, Models (p.diagonal j) (x j))
      (h : ℝ) (hd : ∀ j, dist (s.solo (x j)) (pick F.b.U A z f j) ≤ h) :
    ∃ w, Models p.stack w ∧
      ArrayOf A (fun j => s.solo (x j)) (s.solo w) ∧ dist (s.solo w) y ≤ h

def DirectSums : Prop :=
  ∀ {ι : Type} [OperatorBounds] {F : Pod ι} (A : Safe F.C.mood), Brief F A →
    Cheap F.W.toPace A ∧
    (∀ X, ActualArrayLaws A X) ∧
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

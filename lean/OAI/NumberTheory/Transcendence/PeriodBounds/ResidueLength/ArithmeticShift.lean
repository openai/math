module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.ResidueSeparation
public import Mathlib.GroupTheory.Rank
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Disk

/-!
# Arithmetic recentering

*Arithmetic estimates* §K2, *p-adic Schanuel* Realization of the geometric operands and borrow estimate.

In fact there is no discrepancy at all in recentering quotient
references: independent of cyclic ranks and choice of section.
`Report.operand` and `Report.test`. For recentering arbitrary
capped states we also have the stated change-of-law
estimate (`ResidueTerms.Claims.change_law`). Take any
constant bound N for the cyclic ranks; in arena units the cost
is bounded in terms of N and arena temperature interval alone;
`ResidueTerms.Claims.small` for the asymptotic.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Luster

open Arena OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped unitInterval

section

variable [Digit] {A : Arena} (G : Glow A) (J T : ℝ)
  (X : Type) [Alphabet X] [AddCommGroup X]

variable {X} in
/-- On caps with lower endpoint `-J`. -/
abbrev atDepth (x : A X) : G X := G.record (A.shift x J)

structure Report : Prop where
  isometric {x y : A X} (hx : Caps (-J) T x) (hy : Caps (-J) T y) :
    dist (atDepth G J x) (atDepth G J y) = dist x y
  geo {x y : A X} (hx : Caps (-J) T x) (hy : Caps (-J) T y) (t : I) :
    atDepth G J (chord x y t) = chord (atDepth G J x) (atDepth G J y) t
  tensor {Y : Type} [Alphabet Y] [AddCommGroup Y] {x : A X} {y : A Y}
      (hx : Caps (-J) T x) (hy : Caps (-J) T y) :
    atDepth G J (x ⊠ y) = atDepth G J x ⊠ atDepth G J y
  toTile {t : ℝ} (ht : -J ≤ t) : atDepth G J (A.anchor X t) = G.tile X (t+J)
  intertwine {Y : Type} [Alphabet Y] [AddCommGroup Y] (e : X ≃+ Y)
      {x : A X} (hx : Caps (-J) T x) :
    run e.toEquiv (atDepth G J x) = atDepth G J (run e.toEquiv x)
  disk (f : C(Circle, A X)) (hf : ∀ z, Caps (-J) T (f z)) :
    ∃ g : C(Circle, G X),
      (∀ z, atDepth G J (f z) = g z) ∧
      ∀ z ∈ Metric.closedBall (0:ℂ) 1,
        Caps (-J) T (fill f z) ∧ atDepth G J (fill f z) = fill g z
  operand {Q K : Type} [Alphabet Q] [Alphabet K] [AddCommGroup Q] [AddCommGroup K]
      (e : X ≃ Q × K) (h : ∀ x y, (e (x+y)).1 = (e x).1 + (e y).1)
      (hJ : 0 ≤ J) {t : ℝ} (ht : 0 ≤ t) :
    let readout := A.read (fun x => (e x).1) t
    Caps 0 t readout ∧ Caps 0 t (run e readout) ∧
      run e readout = A.anchor Q t ⊠ A.anchor K 0 ∧
      atDepth G J readout = G.bilevel e (t+J) J
  test {Q K : Type} [Alphabet Q] [Alphabet K] [AddCommGroup Q]
      (e : X ≃ Q × K) (h : ∀ x y, (e (x+y)).1 = (e x).1 + (e y).1)
      (hJ : 0 ≤ J) {t : ℝ} (ht : 0 ≤ t)
      {x : A X} (hx : Caps (-J) T x) :
    dist (atDepth G J x) (G.bilevel e (t+J) J) = dist x (A.read (fun z => (e z).1) t)

end

/-- Canonical drum for a ribbon. -/
def drum [Digit] {ι : Type} [Fintype ι] [DecidableEq ι] (L : DigitBand ι) :
    CyclicCoordinates (Labels L) where
  Ix := ι
  n i := (L i).len
  roll := .refl _

section
open scoped Alphabet

variable [Digit] {X Q K : Type} [Alphabet X] [Alphabet Q] [Alphabet K]
  [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]

/-- Uniformity clause for cyclic rank bounds. -/
structure Quota (e : X ≃ Q × K) : Prop where
  quotient : AddGroup.rank Q ≤ AddGroup.rank X
  kernel : AddGroup.rank K ≤ AddGroup.rank X
  positive : ∃ D : CyclicCoordinates Q, ∀ i, 1 ≤ D.n i
  size (D : CyclicCoordinates Q) (h : ∀ i, 1 ≤ D.n i) : D.size = AddGroup.rank Q
  /-- No need even to require positive exponents for the change-of-law claim,
  as we can always ignore trivial summands. -/
  trim (D : CyclicCoordinates Q) (u : D.Ix → X) (hu : D.Rolls u e) :
    ∃ (d : CyclicCoordinates Q) (v : d.Ix → X), d.Rolls v e ∧ ∀ i, 1 ≤ d.n i

end

open Filter in
open scoped Alphabet in
/-- Uniform version for 10.3 with scale √r, r=log k. -/
def UniformShiftLimit : Prop :=
  ∀ (U : ℝ) (n : ℕ), ∀ ε > (0 : ℝ), ∀ᶠ k : ℝ in atTop,
    ∀ [Digit] {A : Arena} (G : Glow A) (J : ℝ)
    {X Q K : Type} [Alphabet X] [Alphabet Q] [Alphabet K]
    [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K],
    AddGroup.rank X ≤ n →
    ∀ {e : X ≃ Q × K}, GoodChart e →
    ∀ (D : CyclicCoordinates Q) (u : D.Ix → X), D.Rolls u e →
    ∀ x : A X, Caps (-J) (U-J) x → Caps (-J) (U-J) (run e x) →
    dist (run e (atDepth G J x)) (atDepth G J (run e x)) / √(Real.log k) ≤ ε

/-- Recentering and geometry of the operands, including change of law.
`T` in `Report` is the upper endpoint before shift. Depth `J`
is nonnegative for quotient operands; not needed for recentering
itself. All scales and digits as in Glow.
The final two conjuncts are elementary carry facts, in addition
to the cyclic section calculation:
* applicability of that calculation for any split into two bands;
* a non-homomorphic section (translation in the kernel depends
  on the quotient).
-/
def Claims : Prop :=
  ResidueTerms.Claims ∧ CyclicCoordinates.Claims ∧ Arena.Facts ∧ UniformShiftLimit ∧
  (∀ [Digit] {A : Arena} (G : Glow A) (J T : ℝ)
    (X : Type) [Alphabet X] [AddCommGroup X], Report G J T X) ∧
  (∀ [Digit] {X Q K : Type} [Alphabet X] [Alphabet Q] [Alphabet K]
    [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
    {e : X ≃ Q × K}, GoodChart e → Quota e) ∧
  (∀ [Digit] {ι : Type} [Fintype ι] [DecidableEq ι] {B L H : DigitBand ι}
    (p : B.Parts L H), GoodChart p.split ∧
    (drum L).Rolls (fun i => Pi.single i 1) p.split) ∧
  (∀ [Digit],
    let e : DigitRing 2 ≃ DigitRing 1 × DigitRing 1 := DigitRing.chart 1 1 rfl
    GoodChart e ∧
    e (e.symm (-1,0) + e.symm (1,0)) = (0,1) ∧ (1:DigitRing 1) ≠ 0)

end OAI.NumberTheory.Transcendence.PeriodBounds.Luster

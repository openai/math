module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Functoriality

/-!
# Arithmetic transport matrices at complex points

Generic ingredient for the proof of comparison
in marked frames (BettiMarkingLaws).
Following e.g. the étale constructions in IteratedPeriods.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Matrix Module

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open MarkedSystems Cell OAI.NumberTheory.Transcendence.IteratedPeriods Arch

namespace MetricVelocity

section
variable {S : Scheme.{0}} {X : Cell (SFT S)} {x y : S.pt ℂ}
    (hX : Etale.LisseCohomology X)
    (p : ℕ) [Fact p.Prime] (i : ℤ)
    {n : Type} [DecidableEq n] [Fintype n]
    (a : Basis n ℚ (X.HB x ℚ i))
    (b : Basis n ℚ (X.HB y ℚ i))
    (q : OAI.NumberTheory.Transcendence.Curves.Paths.ComplexEtalePath x y)

/-- Étale basis under comparison; `m.et` for markings. -/
abbrev struck (l : X.Leg (toGeomPt x)) (j : n) :=
  l.arrow.etLift p i (pt_idC x) (a j)

/-- The matrix expresses arithmetic transport. -/
def Reads (g : GL n ℚ_[p]) : Prop :=
  ∀ (l : X.Leg (toGeomPt x)) (r : X.Leg (toGeomPt y)),
    Expresses g.val ((hX.transportTower p i l r q).rat ∘ struck p i a l)
      (struck p i b r)

/-- Transport matrix. -/
def stroke : GL n ℚ_[p] :=
  Classical.epsilon (Reads hX p i a b q)

end

class Rules : Prop where
  reads {S : Scheme.{0}} {X : Cell (SFT S)} {x y : S.pt ℂ} (hX : Etale.LisseCohomology X)
      (p : ℕ) [Fact p.Prime] (i : ℤ)
      {n : Type} [DecidableEq n] [Fintype n]
      (a : Basis n ℚ (X.HB x ℚ i)) (b : Basis n ℚ (X.HB y ℚ i))
      (q : OAI.NumberTheory.Transcendence.Curves.Paths.ComplexEtalePath x y) (g : GL n ℚ_[p]) :
    Reads hX p i a b q g ↔ g = stroke hX p i a b q
  trans {S : Scheme.{0}} {X : Cell (SFT S)} {x y z : S.pt ℂ} (hX : Etale.LisseCohomology X)
      (p : ℕ) [Fact p.Prime] (i : ℤ)
      {n : Type} [DecidableEq n] [Fintype n]
      (a : Basis n ℚ (X.HB x ℚ i)) (b : Basis n ℚ (X.HB y ℚ i)) (c : Basis n ℚ (X.HB z ℚ i))
      (q : OAI.NumberTheory.Transcendence.Curves.Paths.ComplexEtalePath x y) (r : OAI.NumberTheory.Transcendence.Curves.Paths.ComplexEtalePath y z) :
    stroke hX p i a c (q.trans r) =
      stroke hX p i b c r * stroke hX p i a b q
  refl {S : Scheme.{0}} {X : Cell (SFT S)} {x : S.pt ℂ} (hX : Etale.LisseCohomology X)
      (p : ℕ) [Fact p.Prime] (i : ℤ)
      {n : Type} [DecidableEq n] [Fintype n]
      (a : Basis n ℚ (X.HB x ℚ i)) :
    stroke hX p i a a (.refl _) = 1
  continuous {S : Scheme.{0}} {X : Cell (SFT S)} {x y : S.pt ℂ} (hX : Etale.LisseCohomology X)
      (p : ℕ) [Fact p.Prime] (i : ℤ)
      {n : Type} [DecidableEq n] [Fintype n]
      (a : Basis n ℚ (X.HB x ℚ i)) (b : Basis n ℚ (X.HB y ℚ i)) :
    Continuous (stroke hX p i a b)
  integral {S : Scheme.{0}} {X : Cell (SFT S)} {x y : S.pt ℂ} (hX : Etale.LisseCohomology X)
      (p : ℕ) [Fact p.Prime] (i : ℤ)
      {n : Type} [DecidableEq n] [Fintype n]
      (a : Basis n ℚ (X.HB x ℚ i)) (b : Basis n ℚ (X.HB y ℚ i))
      (ha : X.IntegralBasis x i a) (hb : X.IntegralBasis y i b)
      (q : OAI.NumberTheory.Transcendence.Curves.Paths.ComplexEtalePath x y) :
    ∃ g : GL n ℤ_[p], GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) g =
      stroke hX p i a b q
  pull {S T : Scheme.{0}} {X : Cell (SFT S)} {Y : Cell (SFT T)}
      (hX : Etale.LisseCohomology X) (hY : Etale.LisseCohomology Y)
      (p : ℕ) [Fact p.Prime] (i : ℤ)
      {n : Type} [DecidableEq n] [Fintype n]
      {f : T ⟶ S} {u : Y.Along X f} (hu : u.IsCart)
      {x y : S.pt ℂ} {z w : T.pt ℂ} (e : f.pt z = x) (d : f.pt w = y)
      {a : Basis n ℚ (X.HB x ℚ i)} {b : Basis n ℚ (X.HB y ℚ i)}
      {c : Basis n ℚ (Y.HB z ℚ i)} {k : Basis n ℚ (Y.HB w ℚ i)}
      (ha : ∀ j, u.pullB ℚ i e (a j) = c j)
      (hb : ∀ j, u.pullB ℚ i d (b j) = k j) (q : OAI.NumberTheory.Transcendence.Curves.Paths.ComplexEtalePath z w) :
    stroke hY p i c k q = stroke hX p i a b (OAI.NumberTheory.Transcendence.Curves.Paths.mapEtalePath f e d q)

end MetricVelocity

open MetricVelocity in
lemma Marking.DefinesArithmeticTransport.stroke_tr [Rules]
    {H : Hall} {X : Cell (SchFT H.A)} {p : ℕ} [Fact p.Prime]
    {n : Type} [DecidableEq n] [Fintype n] {i : ℤ} {m : Marking H n X i}
    {R : ArithmeticSystem p H n} (h : m.DefinesArithmeticTransport R) (s t : H.Mark) (q) :
    stroke h.ready p i (m.b s) (m.b t) q = R.tr s t q :=
  ((Rules.reads ..).mp (fun l r => ⟨h.tr s t q l r⟩)).symm

end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies

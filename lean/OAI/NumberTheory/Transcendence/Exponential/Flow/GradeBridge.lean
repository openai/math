module

public import OAI.NumberTheory.Transcendence.Exponential.Flow.Rotation
public import OAI.NumberTheory.Transcendence.Groups.Affine.Defs
public import OAI.NumberTheory.Transcendence.Groups.Group.Relations
public import Mathlib.Algebra.DualNumber

/-!
# Algebraic setting of the flow theorem

Applicability bridge for P4 (`thm:flows`). As usual for linear algebraic
groups in characteristic zero, we take the groups themselves presented
as Zariski-closed subgroups of GL over a geometric field (here ℂ).
The embedding is the rational matrix realization used for “entries”,
arithmetic subgroups, Lie algebras and coordinates of morphisms.

* Definition over ℚ: cut out by equations over ℚ.
* Absolute almost simplicity: over ℂ, connected noncommutative and
  no proper nontrivial connected closed normal subgroups
  (Zariski topology). We do not take Lie algebra simplicity as input.
* Real points in this presentation are exactly the real matrices
  belonging to the group.
* Lie over ℚ (resp. ℝ) is tangent at 1 over ℚ (resp. ℝ):
  dual-number test on defining ideal, standard matrix bracket.

The bridge produces a real `Model` for the actual group in the flow
theorem, with the actual Lie algebra. Noncompactness is not needed.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Flow

open Groups Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Bridge

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Zero set of its vanishing ideal over K, in coordinates on GL
(matrix entries and inverse entries). -/
def CutOut (K : Type) [Field K] [Algebra K ℂ] (S : Set (GL ι ℂ)) : Prop :=
  ∀ g, (∀ f ∈ GLRelations K S, MvPolynomial.aeval (glEntries g) f = 0) → g ∈ S

/-- Connected absolutely almost simple ℚ-group. -/
structure Absolute (G : Subgroup (GL ι ℂ)) : Prop where
  cutOut : CutOut ℚ (G : Set (GL ι ℂ))
  connected : ZConnected (G : Set (GL ι ℂ))
  nonabelian : ∃ x y : G, x * y ≠ y * x
  normal (H : Subgroup (GL ι ℂ)) (hp : H < G) (hc : ZClosed (H : Set (GL ι ℂ)))
    (hn : (H.subgroupOf G).Normal) (hz : ZConnected (H : Set (GL ι ℂ))) : H = ⊥

def realPoints (G : Subgroup (GL ι ℂ)) : Subgroup (GL ι ℝ) :=
  G.comap (GeneralLinearGroup.map (algebraMap ℝ ℂ))

def realCC (G : Subgroup (GL ι ℂ)) : Subgroup (GL ι ℝ) :=
  (Subgroup.connectedComponentOfOne (realPoints G)).map (realPoints G).subtype

/-- Matrix coordinates of 1 + εX (inverse 1 − εX). -/
def dualEntries {K : Type} [Field K] (X : Matrix ι ι K) :
    Bool × ι × ι → DualNumber K
  | (false, i, j) => ⟨(1 : Matrix ι ι K) i j, X i j⟩
  | (true, i, j) => ⟨(1 : Matrix ι ι K) i j, -X i j⟩

def Tangent (G : Subgroup (GL ι ℂ)) {K : Type} [Field K] [CharZero K] (X : Matrix ι ι K) : Prop :=
  ∀ f ∈ GLRelations ℚ (G : Set (GL ι ℂ)), MvPolynomial.aeval (dualEntries X) f = 0

/-- Q-points to real points, on matrix coordinates. -/
def fromRat (X : Matrix ι ι ℚ) : Mat ι := X.map (algebraMap ℚ ℝ)

end Bridge

open Bridge

/-- Applicability and corroborations for the flow theorem. -/
structure AlgebraicBridge : Prop where
  /-- Real model, with exact Lie algebra. -/
  model {ι : Type} [Fintype ι] [DecidableEq ι]
      {G : Subgroup (GL ι ℂ)} (h : Absolute G) :
    Nonempty ι ∧
    ∃ p : Model (realCC G), p.Rational ∧ p.Simple ∧
        (∀ X, X ∈ p.L ↔ Tangent G X) ∧
        (∀ X, fromRat X ∈ p.L ↔ Tangent G X)

  /-- Agreement with standard shared `Groups` definitions (in
  particular with the polynomial Zariski topology over ℂ). -/
  equations {ι : Type} [Fintype ι] [DecidableEq ι] (s : Set (GL ι ℂ)) :
    (CutOut ℂ s ↔ ZClosed s) ∧ (CutOut ℚ s ↔ ZClosed s ∧ DefinedOver ℚ s)

  /-- Equivalence of nilpotence conventions. -/
  nil {ι : Type} [Fintype ι] [DecidableEq ι]
      {G : Subgroup (GL ι ℝ)} {p : Model G}
      (hs : p.Simple) (X : p.L) :
      IsNilpotent X.val ↔ IsNilpotent (LieAlgebra.ad ℝ p.L X)

  /-- A circle morphism over the real subfield gives, on real points,
  a homomorphism into G(ℝ) with matrix entries polynomial in real
  coordinates over F (just unpack the coordinate-ring statement
  that each entry comes from the circle coordinate ring, the
  quotient by `x² + y² = 1`). For any such homomorphism, we really
  can view it as valued in the identity component. -/
  circle {ι : Type} [Fintype ι] [DecidableEq ι]
      {G : Subgroup (GL ι ℂ)} {F : IntermediateField qbar ℂ}
      (ρ : Circle →* realPoints G)
      (h : ∀ i j, ∃ p : MvPolynomial Bool F, ∀ z : Circle,
        (mat (ρ z) i j : ℂ) = MvPolynomial.aeval
          (fun b : Bool => if b then ((z : ℂ).re : ℂ) else ((z : ℂ).im : ℂ)) p) :
    ∃ ρ₀ : Circle →* realCC G, CircleOver F ρ₀ ∧ ∀ z, (ρ₀ z).val = (ρ z).val

  /-- No obstruction, rewritten using rational Lie subalgebras. -/
  obs {I : Type} [Finite I] {ι : I → Type}
      [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
      {G : ∀ i, Subgroup (GL (ι i) ℝ)}
      (p : ∀ i, Model (G i)) (hp : ∀ i, (p i).Rational)
      (R : ∀ i, Rotation (G i)) :
    NoObstruction p R ↔
    ∀ L : LieSubalgebra ℚ (∀ i, Matrix (ι i) (ι i) ℚ),
      (L : Set (∀ i, Matrix (ι i) (ι i) ℚ)) ⊂ {X | ∀ i, fromRat (X i) ∈ (p i).L} →
      ¬ ∀ t, (fun i => (R i).Z t) ∈
        Submodule.span ℝ ((fun X i => fromRat (X i)) '' (L : Set (∀ i, Matrix (ι i) (ι i) ℚ)))

end OAI.NumberTheory.Transcendence.Exponential.Flow

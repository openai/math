module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Comparison systems, conjugation, and level four

A system recipe specifies which framed cohomology systems are conjugate and
which matrices describe the Galois action at 2. An action with level four
is trivial modulo four on a suitable lattice.
-/

@[expose] public noncomputable section
open Matrix Function

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Groups

/-- A recipe. We care about these predicates just for `σ` fixing the
algebraic numbers.

* `conjugate σ K X Y`: systems X,Y come from the same pair by embeddings
  `s, σ∘s`, with same de Rham basis, `s` landing in `K`.
* `action σ X v`: system X conjugate from a pair over a field fixed by `σ`,
  with étale action of `σ` given by `v` in the Betti basis. -/
structure SystemRecipe where
  conjugate {n : Type} [DecidableEq n] [Fintype n] :
    GalC → IntermediateField ℚ ℂ → RSys ⊤ HT n → RSys ⊤ HT n → Prop
  action {n : Type} [DecidableEq n] [Fintype n] :
    GalC → RSys ⊤ HT n → GL n ℚ_[2] → Prop

def IsStandardTate (X : RSys ⊤ HT Unit) : Prop :=
  X.P () () = 2 * Real.pi * Complex.I ∧
  ∀ t : HT, X.T t () () = ((t.1 : ℂ) * t.2)⁻¹

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

/-- Arrow of systems, respecting the action at 2 and with de Rham
matrix fixed by `σ`. We allow arbitrary rational Hodge maps with
these properties. -/
structure IsEquivariantHodgeMap (σ : GalC) (X : RSys ⊤ HT n) (v : GL n ℚ_[2])
    (Y : RSys ⊤ HT m) (w : GL m ℚ_[2]) (f : Matrix m n ℚ) : Prop where
  hodge : X.IsHom Y (f.map (algebraMap ℚ ℂ))
  fixed : twist σ (X.dR Y (f.map (algebraMap ℚ ℂ))) =
    X.dR Y (f.map (algebraMap ℚ ℂ))
  commutes : w.val * f.map (algebraMap ℚ ℚ_[2]) =
    f.map (algebraMap ℚ ℚ_[2]) * v.val

/-- Certifying the action of σ on a basic system via its presentation.
Here and below the action on Tate is taken to be 1: for use with
σ fixing the algebraic numbers. -/
inductive HasLevelAction (R : SystemRecipe) (σ : GalC) :
    ∀ {n : Type} [DecidableEq n] [Fintype n], RSys ⊤ HT n → GL n ℚ_[2] → Prop
  | unit : HasLevelAction R σ (.unit ..) 1
  | tate {X} : IsStandardTate X → HasLevelAction R σ X 1
  | of {n : Type} [DecidableEq n] [Fintype n] {X : RSys ⊤ HT n} {v} :
      R.action σ X v → HasLevelAction R σ X v
  | dual {n : Type} [DecidableEq n] [Fintype n] {X : RSys ⊤ HT n} {v} :
      HasLevelAction R σ X v → HasLevelAction R σ X.dual (glDual v)
  | sum {n : Type} [DecidableEq n] [Fintype n] {X : RSys ⊤ HT n} {v}
      {m : Type} [DecidableEq m] [Fintype m] {Y : RSys ⊤ HT m} {w} :
      HasLevelAction R σ X v → HasLevelAction R σ Y w →
      HasLevelAction R σ (X.sum Y) (glSum (v, w))
  | tens {n : Type} [DecidableEq n] [Fintype n] {X : RSys ⊤ HT n} {v}
      {m : Type} [DecidableEq m] [Fintype m] {Y : RSys ⊤ HT m} {w} :
      HasLevelAction R σ X v → HasLevelAction R σ Y w →
      HasLevelAction R σ (X.tens Y) (glTens (v, w))
  | mono {n : Type} [DecidableEq n] [Fintype n] {X : RSys ⊤ HT n} {v}
      {m : Type} [DecidableEq m] [Fintype m] {Y : RSys ⊤ HT m} {w} {f} :
      HasLevelAction R σ Y w → IsEquivariantHodgeMap σ X v Y w f →
      Injective (f.map (algebraMap ℚ ℂ)).mulVec → HasLevelAction R σ X v
  | epi {n : Type} [DecidableEq n] [Fintype n] {X : RSys ⊤ HT n} {v}
      {m : Type} [DecidableEq m] [Fintype m] {Y : RSys ⊤ HT m} {w} {f} :
      HasLevelAction R σ X v → IsEquivariantHodgeMap σ X v Y w f →
      Surjective (f.map (algebraMap ℚ ℂ)).mulVec → HasLevelAction R σ Y w

/-- Trivial mod four in some lattice. -/
def IsTrivialModFourOnLattice (v : GL n ℚ_[2]) : Prop :=
  ∃ (b : GL n ℚ_[2]) (g : GL n ℤ_[2]),
    v = b * GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) g * b⁻¹ ∧
    GeneralLinearGroup.map (PadicInt.toZModPow 2) g = 1

def HasLevelFour (R : SystemRecipe) (K : IntermediateField ℚ ℂ) (X : RSys ⊤ HT n) : Prop :=
  ∀ σ, Fixes σ K → ∃ v, HasLevelAction R σ X v ∧ IsTrivialModFourOnLattice v

end OAI.NumberTheory.Transcendence.IteratedPeriods

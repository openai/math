module

public import Mathlib.Analysis.Real.Sqrt
public import OAI.NumberTheory.Langlands.BiproDefs
public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.ShapeBatch
public import OAI.NumberTheory.Langlands.AcBasic

/-!
# Motions on matched pairs

Interface abstracting the shear argument for recording (SymPowers §7.1,
P2 and P4).

Each left and right position (both indexed by `I`) has nonzero object. A motion
on such a family assigns displacement to an array of automorphisms of the pair
objects. It obeys triangle inequality, local invariance, amplification,
triangular contraction, and bounds on displacements of shears.

The model application fixes a flag with separating permutations. Act in
each sector by tensoring the entries on pairs matched by the permutation;
take displacement of the overall repeated flag.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Recording

open scoped Ac

/-- One object per left and right position. -/
structure Room (I : Type) (C : Ac.{0}) where
  left : I → C
  right : I → C

namespace Room

variable {I : Type} {C : Ac.{0}} (A : Room I C)

/-- All positions have positive length. -/
def Pos [Abel C] [Measured C] : Prop :=
  (∀ i, 0 < len C (A.left i)) ∧ ∀ j, 0 < len C (A.right j)

def twice : Room I C := ⟨fun i => bip (A.left i) (A.left i), A.right⟩

def copies {J : Type} (P : ∀ i, BiproData (fun _ : J => A.left i)) : Room I C :=
  ⟨fun i => (P i).obj, A.right⟩

variable [Tensor C]

/-- The object at pair `i, j`. -/
abbrev pair (i j : I) := A.left i ⊗ₒ A.right j

/-- Endomorphism array. -/
abbrev End := (i j : I) → Mor (A.pair i j) (A.pair i j)

def Auto (f : A.End) : Prop := ∀ i j, (f i j).IsIso

def ofLeft (f : ∀ i, Mor (A.left i) (A.left i)) : A.End :=
  fun i j => f i ▷ₐ A.right j

def ofRight (f : ∀ j, Mor (A.right j) (A.right j)) : A.End :=
  fun i j => A.left i ◁ₐ f j

/-- Upper shear, on doubling on the left. -/
def shear (f : A.End) : A.twice.End :=
  fun i j => aid _ + (bip.snd ▷ₐ A.right j) ≫ₐ f i j ≫ₐ (bip.inl ▷ₐ A.right j)

/-- Enlargement by tensor product with local extra factors, including change of basis.
Pair objects change by a canonical front-aligned isomorphism. -/
structure Boost where
  target : Room I C
  extra : Room I C
  left : ∀ i, IsoA (target.left i) (A.left i ⊗ₒ extra.left i)
  right : ∀ j, IsoA (target.right j) (A.right j ⊗ₒ extra.right j)

namespace Boost

variable {A} (b : A.Boost)

/-- Enlarged pair isometric to original pair with extras. -/
def pairIso (i j : I) :
    IsoA (b.target.pair i j) (A.pair i j ⊗ₒ b.extra.pair i j) :=
  ((b.left i).tensor (b.right j)).trans (tInterchange ..)

def map (f : A.End) : b.target.End :=
  fun i j => (b.pairIso i j).hom ≫ₐ (f i j ▷ₐ b.extra.pair i j) ≫ₐ (b.pairIso i j).inv

end Boost

/-- Upper triangular with diagonal f, after taking left copies. -/
def Upper {J : Type} [LinearOrder J] (P : ∀ i, BiproData (fun _ : J => A.left i))
    (f : A.End) (g : (A.copies P).End) : Prop :=
  (∀ i j k, ((P i).incl k ▷ₐ A.right j) ≫ₐ g i j ≫ₐ ((P i).proj k ▷ₐ A.right j) = f i j) ∧
  ∀ i j k l, k < l →
    ((P i).incl k ▷ₐ A.right j) ≫ₐ g i j ≫ₐ ((P i).proj l ▷ₐ A.right j) = 0

/-- Rank bound on an array. -/
def Small [Abel C] [Measured C] (f : A.End) (δ : ℝ) : Prop :=
  ∀ i j, (len C).rk (f i j) ≤ δ * len C (A.pair i j)

end Room

variable (I : Type) (C : Ac.{0}) [Tensor C] [Abel C] [Measured C]

/-- A displacement function. Only values on automorphism arrays matter. -/
structure Motion where
  cost (A : Room I C) (f : A.End) : ℝ

namespace Motion

variable {I C} (m : Motion I C)

def shear (A : Room I C) (f : A.End) : ℝ := m.cost _ (A.shear f)

/-- Abstract displacement axioms with right-local bit bound `δ` and support bound
`L * sqrt ε` for arrays of relative rank at most ε everywhere. -/
structure Good (L δ : ℝ) : Prop where

  nonneg : ∀ (A) (f : A.End), A.Pos → A.Auto f → 0 ≤ m.cost A f
  triangle : ∀ (A) (f g : A.End), A.Pos → A.Auto f → A.Auto g →
    m.cost A (fun i j => f i j ≫ₐ g i j) ≤ m.cost A f + m.cost A g
  cost_left : ∀ (A : Room I C) (f : ∀ i, Mor (A.left i) (A.left i)),
    A.Pos → (∀ i, (f i).IsIso) → m.cost A (A.ofLeft f) = 0
  boost : ∀ (A) (b : A.Boost) (f), A.Pos → b.extra.Pos → A.Auto f →
    m.cost b.target (b.map f) = m.cost A f
  upper : ∀ (A) {J : Type} [Finite J] [LinearOrder J] [Nonempty J]
      (P : ∀ i, BiproData (fun _ : J => A.left i)) (f : A.End) (g : (A.copies P).End),
    A.Pos → A.Auto f → (A.copies P).Auto g → A.Upper P f g →
    m.cost A f ≤ m.cost _ g
  bit : ∀ (A : Room I C) (f : ∀ j, Mor (A.right j) (A.right j)), A.Pos →
    m.shear A (A.ofRight f) ≤ δ
  support : ∀ (A) (f : A.End) (ε : ℝ), 0 ≤ ε → A.Pos → A.Small f ε →
    m.shear A f ≤ L * √ε

end Motion

end OAI.NumberTheory.Langlands.Recording

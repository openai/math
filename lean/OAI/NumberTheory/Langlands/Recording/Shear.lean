module

public import OAI.NumberTheory.Langlands.Recording.Tests
public import OAI.NumberTheory.Langlands.AbelRat

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Recording

open scoped Ac

namespace Room

variable {I : Type} {C : Ac.{0}} [Tensor C] (A : Room I C)

def id : A.End := fun _ _ => aid _

def thenDo (f g : A.End) : A.End := fun i j => f i j ≫ₐ g i j

def entry {J : Type} (P : ∀ i, BiproData (fun _ : J => A.left i))
    (g : (A.copies P).End) (row col : J) : A.End :=
  fun i j => ((P i).incl col ▷ₐ A.right j) ≫ₐ g i j ≫ₐ ((P i).proj row ▷ₐ A.right j)

variable [Abel C]

def Projects (f : A.End) (S : A.Cuts) : Prop :=
  A.thenDo f f = f ∧ ∀ i j, (f i j).range = S i j

end Room

namespace Motion

variable {I : Type} {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [QLinear C]

/-- Shear bounds. -/
structure Rules (m : Motion I C) (A : Room I C) : Prop where
  nonneg : ∀ f, 0 ≤ m.shear A f
  zero : m.shear A 0 = 0
  neg : ∀ f, m.shear A (-f) = m.shear A f
  add : ∀ f g, m.shear A (f + g) ≤ m.shear A f + m.shear A g
  smul : ∀ (q : ℚ) f, m.shear A (q • f) ≤ m.shear A f

  left : ∀ f, m.shear A (A.ofLeft f) = 0
  thenDo : ∀ f g, m.shear A (A.thenDo f g) ≤ 16 * (m.shear A f + m.shear A g)
  boost : ∀ (b : A.Boost) f, b.extra.Pos → m.shear b.target (b.map f) = m.shear A f
  involution : ∀ f, A.thenDo f f = A.id → m.cost A f ≤ 3 * m.shear A f
  assemble : ∀ {J : Type} [Finite J] [Nonempty J] P (g : (A.copies (J := J) P).End)
    {ε : ℝ}, (∀ r c, m.shear A (A.entry P g r c) ≤ ε) →
      m.shear _ g ≤ Nat.card J ^ 2 * 16 ^ 2 * ε
  entry : ∀ {J : Type} [Finite J] [Nonempty J] P (g : (A.copies (J := J) P).End) (r c : J),
    m.shear A (A.entry P g r c) ≤ Nat.card J * 16 ^ 2 * m.shear _ g

end Motion

/-- The recording/shear theorem interface. All bounds use arbitrary fixed
support constant `L`. Only the threshold for the bit bound `δ` must be
uniform in the categories, positions and tests of bounded complexity. -/
class HasShear : Prop where
  /-- Pointwise shear ring estimates. -/
  rules : ∀ {I : Type} {C : Ac.{0}} [Tensor C] [Abel C] [Measured C]
    [TensorMeasured C] [QLinear C]
    {m : Motion I C} {L δ : ℝ}, m.Good L δ →
    ∀ A, A.Pos → m.Rules A
  /-- Cheap inner inverse over an enlargement. -/
  inner (L ε : ℝ) : 0 ≤ L → 0 < ε → ∃ δ > 0,
    ∀ {I : Type} [Finite I] {C : Ac.{0}} [Tensor C] [Abel C] [Measured C]
      [TensorMeasured C] [QLinear C] [Flex C]
      {m : Motion I C}, m.Good L δ →
      ∀ A f, A.Pos → m.shear A f ≤ δ →
      ∃ (b : A.Boost) (Y : b.target.End), b.extra.Pos ∧ m.shear _ Y ≤ ε ∧
        let g := b.map f
        b.target.thenDo g (b.target.thenDo Y g) = g
  /-- Adjust a projector for `S` to one for `T`, at rank cost their distance. -/
  correct : ∀ {I : Type} {C : Ac.{0}} [Tensor C] [Abel C] [Measured C]
      [TensorMeasured C] [QLinear C] [Flex C]
      {A : Room I C} {f : A.End} {S T : A.Cuts} {ε : ℝ},
      A.Projects f S → A.Close S T ε → ∃ g, A.Projects g T ∧ A.Small (f - g) ε

  /-- Cheap splitting of a local kernel cut. -/
  projection (L ε : ℝ) : 0 ≤ L → 0 < ε → ∃ η > 0, ∀ N : ℕ, ∃ δ > 0,
    ∀ {I : Type} [Finite I] {C : Ac.{0}} [Tensor C] [Abel C] [Measured C]
      [TensorMeasured C] [QLinear C] [Flex C]
      {m : Motion I C}, m.Good L δ →
      ∀ {A : Room I C} {S}, A.Pos → A.Test S η N →
      ∃ (b : A.Boost) (f : b.target.End), b.extra.Pos ∧ m.shear _ f ≤ ε ∧
        b.target.Projects f (b.sub S)

end OAI.NumberTheory.Langlands.Recording

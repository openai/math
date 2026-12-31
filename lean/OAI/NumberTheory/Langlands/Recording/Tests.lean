module

public import OAI.NumberTheory.Langlands.Recording.Motion
public import OAI.NumberTheory.Langlands.QLinear.QLinear

/-! # Local tests for recording -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Recording
open scoped Ac

variable {I : Type} {C : Ac.{0}} [Tensor C]

namespace Room

variable (A B : Room I C)

abbrev Arr := (i j : I) → Mor (A.pair i j) (B.pair i j)

/-- Separated sum of at most `N` rectangles. Local maps may only depend on one side index. -/
def RectSum (f : A.Arr B) (N : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J)
      (l : J → ∀ i, Mor (A.left i) (B.left i))
      (r : J → ∀ j, Mor (A.right j) (B.right j)),
    Fintype.card J ≤ N ∧ f = ∑ k, fun i j => l k i ⊗ₐ r k j

variable [Abel C] [Measured C]

abbrev Cuts := (i j : I) → Sb (A.pair i j)

/-- The target lengths are bounded by `N` times the input lengths, locally. -/
def Fits (N : ℕ) : Prop :=
  (∀ i, len C (B.left i) ≤ N * len C (A.left i)) ∧
  (∀ j, len C (B.right j) ≤ N * len C (A.right j))

/-- Distance bound for cuts in probability units. -/
def Close (S T : A.Cuts) (ε : ℝ) : Prop :=
  ∀ i j, (len C).sbDist (S i j) (T i j) ≤ ε * len C (A.pair i j)

/-- Approximation by a local tensor test. -/
def Test (S : A.Cuts) (ε : ℝ) (N : ℕ) : Prop :=
  ∃ (B : Room I C) (f : A.Arr B), A.Fits B N ∧ A.RectSum B f N ∧
    A.Close S (fun i j => (f i j).ker) ε

/-- Expansion of cuts by amplification. -/
def Boost.sub {A : Room I C} (b : A.Boost) (S : A.Cuts) : b.target.Cuts :=
  fun i j => ((S i j).incl ▷ₐ _ ≫ₐ (b.pairIso i j).inv).range

end Room

/-- Interface for transverse mixing. Compare the inner inverse construction
in SymPowers §7.1. Only size `N` must be uniform.
-/
class HasMixer : Prop where
  mix (ε : ℝ) : 0 < ε → ∃ N : ℕ, ∀ {I : Type} {C : Ac.{0}} [Tensor C] [Abel C] [Measured C]
    [TensorMeasured C] [QLinear C] (A : Room I C) (D : A.End), A.Pos →
    ∃ (b : A.Boost) (T : b.target.End),
      b.extra.Pos ∧ b.target.RectSum b.target T N ∧
      ∀ i j,
        (len C).rk (b.map D i j) -
            (len C).rk (b.map D i j ≫ₐ T i j ≫ₐ b.map D i j) ≤
          ε * len C (b.target.pair i j)

/-- Splitting hypotheses. -/
class Flex (C : Ac.{0}) [Tensor C] [Abel C] [Measured C] : Prop where
  retract : ∀ {X Y : C} (i : Mor X Y), i.Monic → ∃ r, i ≫ₐ r = aid _
  embed : ∀ X Y : C, len C X ≤ len C Y →
    ∃ (B : C) (f : Mor (X ⊗ₒ B) (Y ⊗ₒ B)), 0 < len C B ∧ f.Monic

end OAI.NumberTheory.Langlands.Recording

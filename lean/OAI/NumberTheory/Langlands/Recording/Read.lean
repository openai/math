module

public import OAI.NumberTheory.Langlands.Recording.Tests

/-!
# Selectors of PP relations

For P4, generalize local tests to:
* right-local Boolean algebra controls left-local operation;
* result projected out from kernel (bounded local width);
* get selector of binary relation presented this way.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Recording

open scoped Ac

variable {I : Type} {C : Ac.{0}} [Tensor C]

namespace Room

variable (A B : Room I C)

/-- A single elementary test arrow term:
right local operation `r` followed by left operation `l` controlled by
a right-local system of orthogonal idempotents (`k` bits). -/
def DyRect (f : A.Arr B) (k : ℕ) : Prop :=
  ∃ (L : Type) (_ : Fintype L)
    (l : L → ∀ i, Mor (A.left i) (B.left i))
    (r : ∀ j, Mor (A.right j) (B.right j))
    (q : L → ∀ j, Mor (B.right j) (B.right j)),
    Fintype.card L ≤ 2^k ∧
    (∀ t j, q t j ≫ₐ q t j = q t j) ∧
    (∀ t t' j, t ≠ t' → q t j ≫ₐ q t' j = 0) ∧
    (∀ i j, f i j = ∑ t, l t i ⊗ₐ (r j ≫ₐ q t j))

/-- Sum of at most `N` terms. -/
def DySum (f : A.Arr B) (N k : ℕ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (g : K → A.Arr B),
    Fintype.card K ≤ N ∧ (∀ t, A.DyRect B (g t) k) ∧ f = ∑ t, g t

variable [Abel C]

abbrev Relations := (i j : I) → Sb (bip (A.pair i j) (A.pair i j))

/-- `(p,q)` selects in R over its domain. -/
structure Selects (R : A.Relations) (p q : A.End) : Prop where
  mem (i j) : (bip.lift (p i j) (q i j)).range ≤ R i j
  fixes (i j) : (R i j).incl ≫ₐ bip.fst ≫ₐ p i j = (R i j).incl ≫ₐ bip.fst

def Boost.relation {A : Room I C} (b : A.Boost) (R : A.Relations) : b.target.Relations :=
  fun i j =>
    let act (p : Mor _ (A.pair i j)) :=
      (((R i j).incl ≫ₐ p) ▷ₐ _) ≫ₐ (b.pairIso i j).inv
    (bip.lift (act bip.fst) (act bip.snd)).range

variable [Measured C]

/-- The relation is nearly a PP projection with a controlled test arrow. -/
def DyTest (R : A.Relations) (η : ℝ) (N k : ℕ) : Prop :=
  ∃ (X Y : Room I C) (g : X.Arr Y) (p q : X.Arr A),
    A.Fits X N ∧ A.Fits Y N ∧ X.DySum Y g N k ∧ X.RectSum A p N ∧ X.RectSum A q N ∧
    ∀ i j, (len C).sbDist (R i j) ((bip.lift (p i j) (q i j)).push (g i j).ker) ≤
      η * len C (A.pair i j)

end Room

/-- PP selection theorem. -/
class HasDy : Prop where
  controlled : ∀ {I : Type} {C : Ac.{0}} [Tensor C] [Abel C] [Measured C]
      [TensorMeasured C] [QLinear C] {m : Motion I C} {L δ : ℝ},
      0 ≤ L → 0 ≤ δ → m.Good L δ → ∀ {A : Room I C}, A.Pos →
      ∀ {f k}, A.DyRect A f k → m.shear A f ≤ 10000 * (k + 1 : ℝ) * δ
  selector (L ε : ℝ) : 0 ≤ L → 0 < ε → ∀ N : ℕ, ∃ w > 0,
    ∀ {I : Type} [Finite I] {C : Ac.{0}} [Tensor C] [Abel C] [Measured C]
      [TensorMeasured C] [QLinear C] [Flex C]
      {m : Motion I C} {δ : ℝ} (k : ℕ), 0 ≤ δ → (k + 1 : ℝ) * δ ≤ w → m.Good L δ →
      ∀ {A : Room I C} {R η}, A.Pos → 0 ≤ η → A.DyTest R η N k →
      ∃ (b : A.Boost) (p q : b.target.End), b.extra.Pos ∧
        m.shear _ p ≤ ε + 10 * L * √η ∧ m.shear _ q ≤ ε + 10 * L * √η ∧
        b.target.Selects (b.relation R) p q
  selector_family (L ε : ℝ) : 0 ≤ L → 0 < ε → ∀ N : ℕ, ∃ w > 0,
    ∀ {I : Type} [Finite I] {C : Ac.{0}} [Tensor C] [Abel C] [Measured C]
      [TensorMeasured C] [QLinear C] [Flex C]
      {m : Motion I C} {δ : ℝ} (k : ℕ), 0 ≤ δ → (k + 1 : ℝ) * δ ≤ w → m.Good L δ →
      ∀ {A : Room I C} {F : Type} [Finite F] (R : F → A.Relations) {η},
      A.Pos → 0 ≤ η → (∀ i, A.DyTest (R i) η N k) →
      ∃ b : A.Boost, b.extra.Pos ∧ ∀ i, ∃ p q : b.target.End,
        m.shear _ p ≤ ε + 10 * L * √η ∧ m.shear _ q ≤ ε + 10 * L * √η ∧
        b.target.Selects (b.relation (R i)) p q

end OAI.NumberTheory.Langlands.Recording

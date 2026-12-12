module

public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.ScalarPivot
public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.ScoreTests

/-!
# Pivot formulas

Use integer patterns from `ScalarPivot`. Declared over a commutative ring.

* `skin`: integer coefficients times identity (and a postcomposition
  `post` in the output row, e.g. a projection). Used for two
  matrices: equations alone; and equations stacked with the output.
* `clean`: clears the anchor column on stacked (integer row operations,
  determinant one). Identity pivots.
* `block`: insert gate on right; multiply each row on left by its
  pivot gate inverse. Identity pivots again.
* `test`: row test of these blocks (over the series ring).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.ScalarPivot

open Matrix OAI.NumberTheory.Transcendence.Schanuel.Presentation Tensor

variable (k : ScalarPivot)

/-- false: equations. true: stack. -/
@[implicit_reducible] def Row : Bool → Type
  | false => k.Q
  | true => Option k.Q

@[implicit_reducible] instance (b : Bool) : Fintype (k.Row b) := by
  cases b
  · exact k.fq
  · exact inferInstanceAs (Fintype (Option k.Q))

instance (b : Bool) : DecidableEq (k.Row b) := by
  cases b
  · exact k.dq
  · exact inferInstanceAs (DecidableEq (Option k.Q))

instance : Nonempty (k.Row true) := ⟨none⟩

def mark : ∀ b, k.Row b → k.C
  | false => k.pivot
  | true => k.allPivot

variable {X : Type} [Fintype X] [DecidableEq X]
  {R : Type} [CommRing R]
  (post : k.C → Matrix X X R)

/-- Only Loose columns can use nontrivial posts. -/
def Allows : Prop := ∀ c, post c = 1 ∨ k.Loose c

/-- Equation/output blocks, before scoring or inserting gates. -/
def skin : ∀ b, k.Row b → k.C → Matrix X X R
  | false, q, c => k.eqn q c • 1
  | true, none, c => k.out c • post c
  | true, some q, c => k.eqn q c • 1

/-- Clear (subtract multiples of the output row on stacked). -/
def clean : ∀ b, k.Row b → k.C → Matrix X X R
  | false => k.skin post false
  | true => fun i c => Option.elim i (k.skin post true none c) fun q =>
    k.skin post true (some q) c - k.eqn q k.anchor • k.skin post true none c

variable (v : k.C → GL X R)

/-- Final unscored test blocks. -/
def block (b : Bool) (i : k.Row b) (c : k.C) : Matrix X X R :=
  ((v (k.mark b i))⁻¹).val * k.clean post b i c * (v c).val

/-- Certificate for the proposed pivots. -/
structure Kit : Prop where
  valid : k.Valid
  allows : k.Allows post
  pivoted : ∀ b (i j : k.Row b), k.block post v b i (k.mark b j) = if i = j then 1 else 0

theorem Valid.mark_injective {k : ScalarPivot} (h : k.Valid) (b) : Function.Injective (k.mark b) := by
  cases b
  · exact h.pivot_injective
  · exact h.allPivot_injective

variable [Nonempty X] {J K : Type} [Field K]
  {post : k.C → Matrix X X (Puiseux J K)} {v : k.C → GL X (Puiseux J K)}
variable {k}

abbrev modem (L : Layout ℝ X) : PortLayout := ⟨X, L⟩

def Kit.test (h : k.Kit post v)
    (L : Layout ℝ X) (scores : k.C → ℝ) (b : Bool) :
    Test (modem L) (modem L).sites (k.Row b) k.C J K where
  nonempty := ⟨_, (modem L).zero_mem_sites⟩
  block := k.block post v b
  pivot := ⟨k.mark b, h.valid.mark_injective _⟩
  pivoted i j := (h.pivoted b i j).trans (by congr!)
  score := scores

end OAI.NumberTheory.Transcendence.VolumeComparison.ScalarPivot

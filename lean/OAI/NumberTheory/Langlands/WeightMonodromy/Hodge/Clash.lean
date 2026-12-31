module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Tests

/-!
# Hodge clashes

Interface for the final conflict arguments in P7 `weighted` and
`rational-effectivity` (using the new plan to work with the weighted-trace
towers for both).

The conclusion (`ClashAPI`) rules out certain tests, i.e., prescriptions
of matrices achievable simultaneously at both ends of a tower. To avoid long
dependency chains we isolate the rules defining the possible tests (`Rules`).
The conflict argument itself is not analytic: it proceeds by an intermediate
archive (a package involving abstract rings and CAT(0) cones).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge

open Filter

variable {p : ℕ} [Fact p.Prime]

/-- Pad rows. -/
abbrev Blocks.U (B : Blocks p) := Option B.Y

/-- Coordinates, each with capacity one. -/
abbrev Blocks.Ax (B : Blocks p) (J : ℕ) := B.X ⊕ B.Y ⊕ B.U ⊕ Fin J

/-- Samples at the end of a test. Each of `y`, `z` is indexed by a
slot label `h`; `g` indicates translation (we'll use row at `g * h`). -/
structure Reply (A : Type) (B : Blocks p) (Z : Type) where
  g : AbsGal ℚ
  y : AbsGal ℚ → Matrix B.U B.Y A
  z : AbsGal ℚ → Matrix B.U Z A

/-- Ends of a test. -/
inductive Side
  | terminal
  | center

/-- The kind of tests we can use. At one stage and tolerance ε,
`tiny` indicates a negligible coefficient and `short` a unit, for
the appropriate shell energy (terminal or center). We ask whether
a desired result can be guaranteed on the replies. -/
structure Rules (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] where
  ι : ℤ_[p] →+* A
  tiny : Stage → ℝ → Side → A → Prop
  short : Stage → ℝ → A → Prop
  /-- Can we arrange certain outcomes at all terminals and the center? -/
  can : ∀ {B : Blocks p} {Z : Type}, Stage →
    (Reply A B Z → Prop) → (Reply A B Z → Prop) → Prop

variable {A : Type} [CommRing A]

namespace Rules

variable (r : Rules p A) (B : Blocks p) (s : Stage) (ε : ℝ)

def Near (side : Side) {U X : Type} (M N : Matrix U X A) : Prop :=
  ∀ i j, r.tiny s ε side (M i j - N i j)

/-- View one row block over `A`. -/
def row {B : Blocks p} (i : Fin B.r) (g : AbsGal ℚ) : Matrix B.Y B.X A :=
  (B.row i g).map r.ι

/-- Terminal outcome. The substitution matrix `Θ` is the identity
matrix in case W (where Z=X); in case E it is common to all experiments. -/
def Terminal {Z : Type} (i : Fin B.r) (Θ : Matrix B.X Z A)
    (t : Reply A B Z) : Prop :=
  ∃ Q : Matrix B.U B.Y A, ∀ h,
    r.Near s ε .terminal (t.y h) Q ∧
    r.Near s ε .terminal (t.z h) (Q * r.row i (t.g * h) * Θ)

/-- Center outcome, specifying a defect row of depth `b-d`. -/
def Center {Z : Type} (d : ℕ) (defect : Matrix Unit Z A → Prop)
    (t : Reply A B Z) : Prop :=
  ∀ h, ∃ (Q₀ : Matrix B.U B.Y A) (R : Matrix B.Y Z A)
      (α : A) (e : Matrix Unit Z A),
    let Q := (p : A) ^ (s.b - s.ky) • Q₀
    r.short s ε α ∧ defect e ∧
      Q₀.submatrix some id = α • 1 ∧
      r.Near s ε .center (t.y h) Q ∧
      r.Near s ε .center (t.z h)
        (Q * R + ((p : A) ^ (s.b - d) • (Matrix.single (none : B.U) () (1 : A) * e)))

/-- In W, we need some unit linear combination of the defect entries. -/
def CenterW (d : ℕ) : Reply A B B.X → Prop :=
  r.Center B s ε d (fun e =>
    ∃ v : Matrix B.X Unit A, r.short s ε ((e * v) () ()))

/-- In E, experiment `a` has defect supported on just column `a`. -/
def CenterE {J : ℕ} (a : Fin J) (d : ℕ) : Reply A B (Fin J) → Prop :=
  r.Center B s ε d (fun e =>
    ∃ u : A, r.short s ε u ∧ e = Matrix.single () a u)

/-- W challenge with positive margin δ. -/
def ChallengeW (δ : ℝ) : Prop :=
  ∃ (i : Fin B.r) (d : ℕ), δ * s.b ≤ d ∧ d ≤ s.kx ∧
    r.can s (r.Terminal B s ε i 1) (r.CenterW B s ε d)

/-- E challenge with positive margin δ. -/
def ChallengeE (J : ℕ) (δ : ℝ) : Prop :=
  ∃ (i : Fin B.r) (d : ℕ) (Θ : Matrix B.X (Fin J) A), d ≤ s.b ∧
    δ * s.b + B.r * B.s * (s.b - (s.kx : ℝ)) ≤ J * (d : ℝ) ∧
    ∀ a : Fin J, r.can s (r.Terminal B s ε i Θ) (r.CenterE B s ε a d)

end Rules

/-- The conflict theorem: if the arsenal predicate holds, the tests are
ruled out. -/
class ClashAPI (a : Arsenal) (r : Rules p A) : Prop where
  w (B : Blocks p) (t : Run) (h : a B t) (hw : ∀ i, (t.s i).kx = (t.s i).ky)
      (δ : ℝ) (hδ : 0 < δ) :
    ¬ (∀ ε : ℝ, 0 < ε → ∀ᶠ i in t.u.f, r.ChallengeW B (t.s i) ε δ)
  e (B : Blocks p) (t : Run) (h : a B t) (J : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ¬ (∀ ε : ℝ, 0 < ε → ∀ᶠ i in t.u.f, r.ChallengeE B (t.s i) ε J δ)

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge

module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Board
public import OAI.ArithmeticGeometry.Langlands.Word.Red
public import OAI.ArithmeticGeometry.Langlands.WordFrame
public import OAI.LinearAlgebra.Langlands.PrimitiveVec.Prim
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Jordan estimate: interface to row arithmetic

The inputs to the geometric part of the Jordan estimate.
P7 Jordan §§FS:sec:words... and FS:sec:precision.
At one scale an edge constraint controls house of an integer lifting
the entry at a high row and low column. Rows can be projected, removing
their passive coordinates (called W-coordinates in the manuscript).
The projections give the boxes in the outputs.

We use coefficient words, allowing two places for simultaneous comparison
(needed also for P7 Inertia). The ring `R` in this interface plays one
of two roles:

* a word at a single place, for the two linked scales in the Jordan proof;
* the product of two words, for a one-scale comparison between places.

In both cases there is a *prefix*, a word at one place; and a suffix.
In the two-scale comparison the small scale uses a short prefix.
The large scale has ordinary short prefix for low columns, but
we use a larger prefix for high rows; the latter is through the depth
of the full word on the small scale.

The passive positions need not be the same at different places.
An idempotent per-coordinate (`pass` below) selects the passive
projection of a vector.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open ArithmeticGeometry.Langlands LinearAlgebra.Langlands

open NumberField

/-- Vertex data at a given stage and scale. -/
structure Calls (b : Board) (ι R : Type) where
  row (h : b.High) : b.H h → ι → R
  proj (h : b.High) : b.O h → ι → R
  radius (h : b.High) : ℝ
  low : ι → b.Low
  col (i : ι) : b.L (low i) → ι → R

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
variable {E : Type} [Field E] [NumberField E]
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] {b : Board}
variable (F : Calls b ι R)

/-- Number-field box: `x` lifts to an integer of house at most `r`. -/
def InBox (red : 𝓞 E →+* R) (r : ℝ) (x : R) : Prop :=
  ∃ t, red t = x ∧ house (t : E) ≤ r

/-- Basic constraints on vertex data.

* `red`: reduce a global integer into the scalar ring
* `r`: size for lifting a low prefix
* `a`: loss, allowing subexponential growth
* `pass`: passive coordinate mask/idempotent
-/
structure Calls.Basic (red : 𝓞 E →+* R) (r a : ℝ) (pass : ι → R) : Prop where
  vertex (h : b.High) : Nonempty (b.H h)
  low_vertex (l : b.Low) : Nonempty (b.L l)
  orb_surjective (h) : Function.Surjective (b.orb h)
  primitive (h o) : PrimitiveVec (F.proj h o)
  projected (h x) : (1 - pass) * F.row h x = F.proj h (b.orb h x)
  nonneg (h) : 0 ≤ F.radius h
  trace (h i x y) : b.Edge (F.low i) h x y →
    ∃ t, red t = F.row h y ⬝ᵥ F.col i x ∧ house (t : E) * r ≤ F.radius h * a

/-- The vector `y` fits prescription `x` to precision `k+1`. -/
def Fits {m : ℕ} (k : ℕ) (x : ι → K) (y : ι → Word K m) : Prop :=
  ∃ x', Word.RedVec x' y ∧ ‖x' - x‖ ≤ (((resChar K).val : ℝ) ^ (k + 1))⁻¹

variable {t s : ℕ}

/-- A frame on the low prefix columns. -/
structure Calls.LowFrame (pref : R →+* Word K t) (k : ℕ) : Prop where
  primitive (i x) : PrimitiveVec (pref ∘ F.col i x)
  approx : ∃ f, ApproxBasis f k ∧ ∀ i x, Fits k (f i) (pref ∘ F.col i x)

/-- A frame on suffix rows. Here and below, `tail` is the ring action
on suffixes, and `r` bounds radii considered sharp. -/
def Calls.HighFrame (tail : R →+* Word L s) (k : ℕ) (r : ℝ) : Prop :=
  ∃ (g : ι → b.High), ∃ f, ApproxBasis f k ∧ ∀ i, b.Late (g i) ∧ F.radius (g i) ≤ r ∧
    ∀ x, Fits k (f i) (tail ∘ F.row (g i) x)

/-- Shorthand for the cyclic-span suffix frame index (base line plus d difference lines). -/
abbrev Lines (d : ℕ) := Option (Fin d)

def withOne {d : ℕ} (y : Fin d → R) : Lines d → R := fun
  | none => 1
  | some j => y j

namespace Calls

/-- Recovery data for one passive suffix frame position.

* `v`: passive positions on suffixes
* `f`: basis prescription for **this** position (among the passive positions)
* `d`: cyclic-span dimension minus one

We use a family of sharp sides. Within one orbit block after matching, their projected
rows are the same. On passive coordinates their suffix rows are a common `offset`
plus a vector in a space of differences. Specifically, writing `w` for passive
suffix variables, the difference applied to `w` factors as `y ⬝ᵥ D w`, where
`D w` is a system of independent coordinates (a saturated system). We ask here
that the `(1,y)` across the sides form a controlled basis. From these sides we will
be able to read any line of `D w`; in particular the line `u` specified here. This
line is also part of an outer frame.
-/
structure Recovery (tail : R →+* Word L s) (k : ℕ) (r : ℝ)
    (d : ℕ) (v : Finset ι) (f : v → L) where
  base : b.High
  critical_base : ¬ b.Late base
  side : Lines d → b.High
  critical (j) : ¬ b.Late (side j)
  sharp (j) : F.radius (side j) ≤ r
  link (j) : b.O (side j) → b.O base
  matching (j) : b.Match (side j) base (link j)
  same (j o) : F.proj (side j) o = F.proj base (link j o)
  offset : b.O base → v → Word L s
  D : b.O base → (v → Word L s) →ₗ[Word L s] (Fin d → Word L s)
  surjective (o) : Function.Surjective (D o)
  u : b.O base → v → Word L s
  factors (o) : ∃ c, ∀ w, u o ⬝ᵥ w = c ⬝ᵥ D o w
  fits (o) : Fits k f (u o)
  approx (o) : ∃ g, ApproxBasis g k ∧ ∀ j x, link j (b.orb _ x) = o →
    ∃ y, Fits k (g j) (withOne y) ∧
      ∀ w, (fun i : v => tail (F.row (side j) x i)) ⬝ᵥ w = offset o ⬝ᵥ w + y ⬝ᵥ D o w

/-- Recovery data for passive suffix frame. -/
def Recover (tail : R →+* Word L s) (k : ℕ) (r : ℝ) (d : ℕ) (v : Finset ι) : Prop :=
  ∃ f : v → v → L, ApproxBasis f k ∧ ∀ i, Nonempty (Recovery F tail k r d v (f i))

/-- The sizing loss allowed. -/
def slack (n : ℕ) : ℝ := Real.exp (Real.sqrt n)

/-- Putting the conditions together.

* `rLow` is natural size for lifting a low prefix (house complexity of its tile).
* `rHigh` analogously uses the prefix for suffix tests on high rows;
  equal to `rLow` except on the large scale in the two-scale argument.
* `n` is normalizing divisor tending to infinity, `k` is basis cost parameter.
* `d` is auxiliary frame dimension, `v` is set of passive positions on suffixes.
-/
structure Good (red : 𝓞 E →+* R) (pref : R →+* Word K t) (tail : R →+* Word L s)
    (pass : ι → R) (rLow rHigh : ℝ) (n k d : ℕ) (v : Finset ι) : Prop where
  low_depth : k ≤ t
  suffix_depth : k ≤ s
  basic : F.Basic red rLow (slack n) pass
  low : F.LowFrame pref k
  high : F.HighFrame tail k (rHigh * slack n)
  recover : F.Recover tail k (rHigh * slack n) d v

end Calls

/-- Later sides on a common orbit after matching. Slot index type `J` is finite. -/
structure Family (b : Board) (J : Type) where
  base : b.High
  late_base : b.Late base
  side : J → b.High
  late (j) : b.Late (side j)
  link (j) : b.O base → b.O (side j)
  matching (j) : b.Match base (side j) (link j)

variable {J : Type}

/-- Vectors passing all projected tests on this orbit. -/
def Calls.feasible (red : 𝓞 E →+* R) (fam : Family b J)
    (o : b.O fam.base) : Set (ι → R) :=
  {x | ∀ j, InBox red (F.radius (fam.side j)) (F.proj (fam.side j) (fam.link j o) ⬝ᵥ x)}

/-- The set of vectors has nearly full prefix. -/
def Visible (pref : R →+* Word K t) (δ : ℝ) (B : Set (ι → R)) : Prop :=
  Real.log (Nat.card (ι → Word K t)) ≤ Real.log (((fun x => pref ∘ x) '' B).ncard) + δ

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

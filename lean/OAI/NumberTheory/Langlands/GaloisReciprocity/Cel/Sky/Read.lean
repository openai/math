module

public import OAI.NumberTheory.Langlands.RankedBasic
public import Mathlib.Order.LatticeIntervals
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The local reading on one arc

MS Paper 8, Contact lemma. Finite algebra interface.
`I`: finite set of legs. `T`: partition parts of C. MS units.
We need ≥2 legs, use only age constant per leg (or, for the cuts
whose specialization we *test*, per leg and part). No information
needed even on smaller subarcs of this reading.
-/

@[expose] public section
noncomputable section

open scoped Classical

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky

/-- A length lattice (of window predicates). -/
structure Room where
  U : Type
  [lattice : Lattice U]
  [bot : OrderBot U]
  [ranked : Ranked U]
  zero : rk (⊥ : U) = 0

attribute [instance] Room.lattice Room.bot Room.ranked

structure Amp where
  val : ℝ
  pos : 0 < val

instance (a : Amp) : Fact (0 ≤ a.val) := ⟨a.pos.le⟩

/-- Age in a master of age A. -/
abbrev Level (A : Amp) := Set.Icc 0 A.val

variable {A : Amp} {I T : Type}

/-- Constant-on-parts age data across all the legs. -/
abbrev Script (A : Amp) (I T : Type) := I → T → Level A

/-- Scalar age data as marked. -/
def white (x : I → Level A) : Script A I T := fun i _ => x i

/-- Scalar age data selected in one reading outcome. -/
def hue (x : Script A I T) (o : I → T) : I → Level A := fun i => x i (o i)

/-- One leg only. -/
def ping (i : I) (a : Level A) (k : I) := if k = i then a else ⊥

/-- One leg, one part. -/
def dot (i : I) (t : T) (a : Level A) : Script A I T :=
  fun k u => if k = i ∧ u = t then a else ⊥

/-- Positive difference of ages. -/
def dif (x y : Level A) : ℝ := max (x.1 - y.1) 0

/-- x is ≤ y outside leg i. -/
def Spots (i : I) (x y : I → Level A) : Prop :=
  ∀ k, k ≠ i → x k ≤ y k

/-- Width factor interpretation: R = exp(w); ratio of possible contacts on two legs. -/
structure Rig (A : Amp) (I T : Type) [Fintype T] where
  w : ℝ
  w_pos : 0 < w
  R : ℝ
  one_le : 1 ≤ R
  /-- Part masses. -/
  p : T → ℝ
  nonneg : ∀ t, 0 ≤ p t
  sum_one : ∑ t, p t = 1
  /-- Contact lower bound. Diagonal arbitrary symmetric positive. -/
  α : I → I → ℝ
  pos : ∀ i j, 0 < α i j
  symm : ∀ i j, α i j = α j i
  /-- Integrated contact, only used off diagonal. -/
  γ : I → I → ℝ
  lo : ∀ i j, w * α i j ≤ γ i j
  hi : ∀ i j, γ i j ≤ R * (w * α i j)
  /-- Duration sufficient for all scalar stabilized statements and pair depths. -/
  long : ℝ
  long_pos : 0 < long
  deep : ∀ i j, (A.val + A.val) * (R * α i j) ≤ long

variable [Fintype I] [Fintype T]

def Rig.mass (r : Rig A I T) (x : Script A I T) : ℝ :=
  r.w * ∑ i, ∑ t, r.p t * (x i t).1

/-- Ordered-pair scalar cost. -/
def clash (d : I → I → ℝ) (x y : I → Level A) : ℝ :=
  ∑ i, ∑ j, d i j * dif (x i) (y i) * dif (y j) (x j)

/-- Specialization in the (possibly enlarged) reading categories.
Bottom of depth d ≤ H is `low H d`. -/
structure Projection (A : Amp) (I T : Type) where
  room : ℝ → Room
  s : ∀ H : ℝ, Script A I T → (room H).U
  frame : ∀ H : ℝ, (I → T) → (room H).U
  low : ∀ H : ℝ, ℝ → (room H).U

/-- Outcome fragment in a specialized scalar slot. -/
def Projection.f (P : Projection A I T) (H : ℝ) (o : I → T) (x : I → Level A) :=
  P.s H (white x) ⊓ P.frame H o

def Rig.bottom (r : Rig A I T) (i j : I) (x y : I → Level A) : ℝ :=
  max (dif (y j) (x j) * r.α i j - dif (x i) (y i) * (r.R * r.α i j)) 0

def Rig.ceiling (r : Rig A I T) (i j : I) (x y : I → Level A) : ℝ :=
  (dif (x i) (y i) + dif (y j) (x j)) * (r.R * r.α i j)

/-- Scalar aperture and partition reading rules specialized to one arc.
Only nonnegative durations used. Layer assumptions are immediate length
consequences of passing to shorter readings in each of the two grades:
the intersection in each grade lies in the intersection of the respective
graded pieces.
No assumption that s on general marked inputs splits over outcomes — this
will be *proved*. -/
structure ReadsArc (r : Rig A I T) (P : Projection A I T) : Prop where
  mono {H} : 0 ≤ H → Monotone (P.s H)
  size {H} : 0 ≤ H → ∀ x, rk (P.s H x) = H * r.mass x
  /-- Scalar aperture stabilized length on this family of legs. -/
  cost {H} : r.long ≤ H → ∀ x y,
    rk (P.s H (white x) ⊓ P.s H (white y)) =
    rk (P.s H (white (x ⊓ y))) + clash r.γ x y
  /-- Two depth bounds on a scalar pair aperture. -/
  depth {H} : r.long ≤ H → ∀ {i j : I}, i ≠ j → ∀ {x y},
    Spots i x y → Spots j y x →
    P.s H (white x) ⊓ P.low H (r.bottom i j x y) ≤ P.s H (white y) ∧
    P.s H (white x) ⊓ P.s H (white y) ≤
      P.s H (white (x ⊓ y)) ⊔ P.low H (r.ceiling i j x y)
  /-- Directness of the outcome decomposition. -/
  direct {H} : 0 ≤ H → ∀ b : (P.room H).U, ∑ o, rk (b ⊓ P.frame H o) ≤ rk b
  /-- Scalar slots split. -/
  splits {H} : 0 ≤ H → ∀ x, ∑ o, rk (P.f H o x) = rk (P.s H (white x))
  /-- Single-leg part rule (one inclusion only). -/
  part {H} : 0 ≤ H → ∀ o i a, P.f H o (ping i a) ≤ P.s H (dot i (o i) a)
  /-- Passing to subwindow. -/
  low_s {H d} : 0 ≤ d → d ≤ H → ∀ x, rk (P.s H x ⊓ P.low H d) = rk (P.s d x)
  low_f {H d} : 0 ≤ d → d ≤ H → ∀ o x, rk (P.f H o x ⊓ P.low H d) = rk (P.f d o x)
  layer {h d} : 0 ≤ h → 0 ≤ d → ∀ o x y,
    rk (P.f (h + d) o x ⊓ P.s (h + d) y) ≤
    rk (P.f h o x ⊓ P.s h y) + rk (P.f d o x ⊓ P.s d y)

/--
Output of a reading. One outcome distribution, marginal and marked-contact
formulas up to the variation of the contact across the arc reflected in R.
-/
structure Reflects (r : Rig A I T) (P : Projection A I T) (q : (I → T) → ℝ) : Prop where
  nonneg : ∀ o, 0 ≤ q o
  sum_one : ∑ o, q o = 1
  active : ∀ o, 0 < q o → P.frame 1 o ≠ ⊥
  marginal : ∀ i t, ∑ o, (if o i = t then q o else 0) ≤ r.R ^ 3 * r.p t
  contact {H} : r.long ≤ H → ∀ x y,
    let predicted := ∑ o, q o * clash r.γ (hue x o) (hue y o)
    let actual := rk (P.s H x ⊓ P.s H y) - H * r.mass (x ⊓ y)
    predicted ≤ r.R ^ 3 * actual ∧ actual ≤ r.R ^ 3 * predicted

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky

module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pixel
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pressure
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate

/-!
# Angular stage interface

A stage of the height proof has an ambient compact homogeneous
space (`K`), root pressure surface, calibrated markers, and the
ability to place uniform time bands with specified pixels.

Across stages we ask for compatible directions only as probed by
prime steps, and prices are in units of the product of masses of
a band at its reference time.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Real

/-- Data fixed as stages vary. `good` should be cofinite.
`trace` only matters at good primes and positive exponents. -/
structure Mission where
  r : ℕ
  d : ℕ
  good : Nat.Primes → Prop
  trace : Nat.Primes → ℕ → ℝ
  /-- PNT parameter for `Band.PrimeLaw`. -/
  pnt : ℝ
  /-- Polynomial cost parameter. -/
  C : ℕ
  pos : 0 < C

open Classical in
/-- Unscaled trace. -/
def Mission.scalar (M : Mission) (p : Nat.Primes) (j : ℕ) : ℝ :=
  if M.good p then M.trace p j else 0

/-- Band fee unit inflated for small width, and optionally for
a fine mesh at log resolution P. -/
def Band.cost (b : Band) (s : Side) (C : ℕ) (P : ℝ := 0) : ℝ :=
  b.vol s * ((1+P) / b.w) ^ C

/-- Full support conditions on a pixel partition. -/
def Pixel.Supported {K : Sky} {X : Shape K} (p : Pixel X) : Prop :=
  ∀ i z, (p.shape i).thick z ≠ 0 → X.thick z ≠ 0

/-- Angular stage. -/
structure Stage (M : Mission) extends Mill where
  C : Climate S
  /-- Base row. -/
  v : K.G → Fin M.r → ℝ
  root : Fin M.r → K.G
  pix (s : Side) (b : Band) : Pixel (b.shape D s)
  rep (s : Side) (b : Band) : (pix s b).pane → K.Z

namespace Stage

variable {M : Mission} (L : Stage M)

abbrev pane (s : Side) (b : Band) := (L.pix s b).pane

abbrev X (s : Side) (b : Band) := b.shape L.D s

abbrev thermal (A : Alphabet) (t : ℝ) := L.C.thermal A t

/-- Reading. -/
abbrev tag {A B} (p : Port A B) (t : ℝ) := L.C.tag p t

/-- Sampling precision for representatives. -/
structure Resolution (P : ℝ) (s : Side) (b : Band) : Prop where
  supported : (L.pix s b).Supported
  rep_mem (i : L.pane s b) : L.rep s b i ∈ b.support L.D
  time (i : L.pane s b) {z : L.K.Z} (hz : ((L.pix s b).shape i).thick z ≠ 0) :
    |z.1.toAdd - (L.rep s b i).1.toAdd| ≤ exp (-P)
  err (i : L.pane s b) {z : L.K.Z} (hz : ((L.pix s b).shape i).thick z ≠ 0)
      (j : Fin M.r) :
    |L.v z.2 j - L.v (L.rep s b i).2 j| ≤ exp (-P)

/-- Root labels produce a uniformly-conditioned basis
even after rotation. Here we specify a left inverse. -/
def Spans : Prop :=
  ∀ g, g ∈ L.D.H →
    ∃ w : Fin M.r → Fin M.r → ℝ,
      (∀ i j, |w i j| ≤ M.C) ∧
      ∀ i j, w i ⬝ᵥ L.v (g * L.root j) = if i = j then 1 else 0

/-- Stage laws. The field `L.threshold` comes from the requested level
for applying a PNT estimate and does not enter here. -/
structure Valid (P : ℝ) : Prop where
  sound : L.F.Sound
  climate : L.C.Valid
  good : ∀ p, M.good p → L.K.good p
  prime : Band.PrimeLaw M.pnt L.D
  bounds : ∀ g, g ∈ L.D.H → ∀ j, |L.v g j| ≤ M.C
  root_mem : ∀ i, L.root i ∈ L.D.H
  spans : L.Spans
  active (p : Nat.Primes) (hp : M.good p) (j : ℕ) (hj : 0 < j) (h : M.trace p j ≠ 0) :
    (L.K.frob p) ^ j ∈ L.D.H
  hit (p : Nat.Primes) (hp : M.good p) (j : ℕ) (hj : 0 < j) (k g : L.K.G)
      (hg : g ∈ L.D.H) (h : g * (L.K.disp p j k).2 ∈ L.D.H) :
    L.v (g * (L.K.disp p j k).2) ⬝ᵥ L.v g = M.trace p j
  resolves (s : Side) {b : Band} (h : b.Good) : L.Resolution P s b
  regular (s : Side) {b : Band} (h : b.Good) : (L.X s b).Regular
  budget (s : Side) {b : Band} (h : b.Good) :
    (L.X s b).energy ≤ b.cost s M.C

/-- Budget at log-resolution P. -/
structure Mesh (P : ℝ) : Prop where
  regular (s : Side) {b : Band} (h : b.Good) : ∀ i, ((L.pix s b).shape i).Regular
  cost (s : Side) {b : Band} (h : b.Good) :
    ∑ i, ((L.pix s b).shape i).energy ≤ b.cost s M.C P

/-- Crossing weight exponent, negative on low side. -/
def tune (s : Side) (d : ℕ) : ℝ :=
  match s with
  | .low => -(d:ℝ)
  | .high => d

/-- Exact direction. -/
def ray (s : Side) (d : ℕ) (z : L.K.Z) : Fin M.r → ℝ :=
  fun j => exp (tune s d * z.1.toAdd) * L.v z.2 j

/-- Pixel reading direction at weight d. -/
def dir (s : Side) (b : Band) (d : ℕ) (i : L.pane s b) : Fin M.r → ℝ :=
  L.ray s d (L.rep s b i)

@[simp] lemma tune_zero (s : Side) : tune s 0 = 0 := by cases s <;> simp [tune]

@[simp] lemma ray_zero (s : Side) (z : L.K.Z) : L.ray s 0 z = L.v z.2 := by
  funext j; simp [ray]

end Stage

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

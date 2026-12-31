module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Terrain
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Cross

/-!
# Inverse-transport glyphs on tapes

Glyph underlies a letter in an inverse-transport station. Emitter orientation.
Use the finite-array tape for other arities. Laws parametrized to allow the input
warmup on wide slots only. Cf. P8.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Terrain}

/-- Box used for station readings. We plan to use `2*t.L ≤ L`; strict inequality
for readings leaves room for larger frames. -/
abbrev Terrain.Frame (t : Terrain) (L : ℝ) :=
  {B : Box L // B.band.len < 2 * t.L}

/-- Splitting a box in two by band restriction, with the second part to the right. -/
structure SplitFrame (B C D : t.Frame L) : Prop where
  cle : C ≤ B
  dle : D ≤ B
  cage : C.val.age = B.val.age
  dage : D.val.age = B.val.age
  lo : C.val.band.lo = B.val.band.lo
  mid : C.val.band.hi = D.val.band.lo
  hi : D.val.band.hi = B.val.band.hi

/-- Domain for readings. -/
inductive Zone
  /-- All widths (even negative). -/
  | full
  /-- Only widths exceeding mass. -/
  | broad

@[simp] def Zone.allows (z : Zone) (B : t.Frame L) (w : ℝ) : Prop :=
  match z with
  | .full => True
  | .broad => B.val.mass < w

/-- Width used for approximation bounds. -/
@[simp] def Zone.atWidth (z : Zone) (B : t.Frame L) : ℝ :=
  match z with
  | .full => 0
  | .broad => B.val.age

/-- Glyph: generic slot readings. Slots indexed by frame then width. We often
identify glyphs using only their width-zero readings (stability). -/
abbrev Glyph (t : Terrain) (T : ETape P L) :=
  ∀ (B : t.Frame L) (w : ℝ), (T.S B w).Cut

/-- Ink: local pitched slot readings at one prime.
At relative pitch `i`, we read the glyph belonging to frequency `x + i*log p`
relative to the viewport at `x`. Last arguments are reduction window endpoints. -/
abbrev Ink (t : Terrain) (T : ETape P L) (p : t.good) :=
  ℤ → ∀ (B : t.Frame L) (w a b : ℝ), Sb (P.reduce p a b (T.S B w).obj)

namespace Glyph

variable {T : ETape P L}

/-- Radial stability: the generic isomorphism induced by each slot radix
carries the reading to the reading. -/
def Stable (x : Glyph t T) (z : Zone) : Prop :=
  ∀ (p : Nat.Primes) {B u w}, z.allows B u → z.allows B w → u ≤ w →
    (T.radSG p B u w).push (x B w) = x B u

/-- Stability and exact pullback membership along restriction inclusions.
We include also additivity under cutting a band. -/
structure Pure (x : Glyph t T) (z : Zone) : Prop where
  stable : x.Stable z
  restrict {B C w} : z.allows B w → z.allows C w → C ≤ B →
    (T.resG B C w).pull (x B w) = x C w
  split {B C D w} : SplitFrame B C D → z.allows B w →
    rk (x B w) = rk (x C w) + rk (x D w)

/-- Extra fee per unit rank at width zero. Chosen large enough
that shifted cost there is nonnegative on every cut. -/
def shift (B : Box L) : ℝ := 10 * B.age * B.band.lower

def budget (B : Box L) (r c : ℝ) : ℝ :=
  c * r * B.age ^ 2 * B.band.lower

/-- Net allowance for raw cost (negative degree). -/
def allowance (z : Zone) (B : Box L) (r c m : ℝ) : ℝ :=
  match z with
  | .broad => budget B r c
  | .full => budget B r c - shift B * m

/-- Has approximants (at base length) within budget. -/
def Pays (x : Glyph t T) (z : Zone) (r ε c : ℝ) : Prop :=
  ∀ B : t.Frame L, B.val.band.len = t.L →
    ∃ y : (T.S B (z.atWidth B)).Cut,
      dist (x B (z.atWidth B)) y ≤ ε * r * B.val.age ∧
      -(T.S B (z.atWidth B)).d y ≤ ↑(allowance z B.val r c (rk y))

/-- Uniform approximability at one band length. Parameter `r` is the
reference multiplier, e.g. before taking arrays. -/
def Cheap (x : Glyph t T) (z : Zone) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c, x.Pays z r ε c

/-- Backing of a glyph by clear tape cuts. Their rank is `ρ` times width, and
the glyph rank is `ρ` times box mass. Does not require a restricted SubTape.
-/
structure Backing (x : Glyph t T) (z : Zone) (ρ : ℝ)
    (h : ∀ w, (T.T w).Cut) : Prop where
  clear {w} : 0 ≤ w → (T.T w).Clear (h w)
  length {w} : 0 ≤ w → rk (h w) = ρ * w
  slot {B w} : z.allows B w → rk (x B w) = ρ * B.val.mass
  rad (p) {u w} : 0 ≤ u → u ≤ w →
    (T.radTG p u w).push (h w) ≤ h u
  ev {B w} : z.allows B w → 0 ≤ w →
    (T.evG B w).push (x B w) ≤ h w

/-- Has some clear backing. -/
def Backed (x : Glyph t T) (z : Zone) : Prop := ∃ ρ h, x.Backing z ρ h

end Glyph

namespace Ink

variable {T : ETape P L} {p : t.good}

/-- Compatibility of readings. -/
structure Pure (i : Ink t T p) (z : Zone) : Prop where
  /-- Away-prime radices. -/
  away (j) {q B u w a b} : q ≠ p.val → z.allows B u → z.allows B w → u ≤ w → a ≤ b →
    ((P.reduce p a b).map (T.radS q B u w)).push (i j B w a b) = i j B u a b
  restrict (j) {B C w a b} : z.allows B w → z.allows C w → C ≤ B → a ≤ b →
    ((P.reduce p a b).map (T.res B C w)).pull (i j B w a b) = i j C w a b
  /-- Pullback across crossings, rebasing pitches. -/
  cross (j) {B C w a b k} : z.allows B w → z.allows C w → Cross p k B.val C.val a b →
    (T.cross p B C w a b).pull (i (j+k) B w a b) = i j C w a b
  pre (j) {B w a b c} : z.allows B w → a ≤ b → b ≤ c →
    ((P.place p).slide a b a c (T.S B w).obj).pull (i j B w a c) = i j B w a b
  suf (j) {B w a b c} : z.allows B w → a ≤ b → b ≤ c →
    ((P.place p).slide a c b c (T.S B w).obj).push (i j B w a c) = i j B w b c

/-- Pitched readings attached to a glyph ("strong"). -/
structure For (i : Ink t T p) (z : Zone) (x : Glyph t T) : Prop extends i.Pure z where
  zero {B w a b} : z.allows B w → a ≤ b →
    i 0 B w a b = P.sp p a b (T.S B w) (x B w)
  periodic (j) {B w a b} : z.allows B w → a ≤ b →
    i (j+t.N) B w a b = i j B w a b

/-- Pitch-independent. -/
def Flat (i : Ink t T p) (z : Zone) : Prop :=
  ∀ j {B w a b}, z.allows B w → a ≤ b →
    i j B w a b = i 0 B w a b

/-- A binary strong test (at pitch `j`) splits a glyph at pitch zero,
in all local readings. This suffices for a switch. -/
def Splits (u v : Ink t T p) (z : Zone) (j : ℤ) (x : Glyph t T) : Prop :=
  ∀ {B w a b}, z.allows B w → a ≤ b →
    let k := P.sp p a b (T.S B w) (x B w)
    k ⊓ u j B w a b ⊔ k ⊓ v j B w a b = k

end Ink

end OAI.NumberTheory.Langlands.GaloisReciprocity

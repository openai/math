module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Scale

/-!
# Scalar input for dyadic plateau

Shared forward and inverse (chamber:L8). One request `Weather`
on an arc of the log-frequency circle. It records opposed Busemann sums
in different apertures; we will select a regime where changing
view aperture hardly changes the price.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

/-- A dyadic epoch centered at index `j`. Physical age corresponding to
final age 1. -/
def octave (j : ℕ) : ℝ := 2 ^ j

lemma octave_pos (j) : 0 < octave j := pow_pos (by norm_num) _
lemma octave_succ (j) : octave (j+1) = 2 * octave j := pow_succ' ..
lemma octave_add (j k) : octave (j+k) = octave j * octave k := pow_add ..
lemma octave_mono : Monotone octave :=
  fun _ _ h => pow_le_pow_right₀ (by norm_num) h
lemma octave_zero : octave 0 = 1 := pow_zero _

structure Weather where
  /-- Root arc; all computations restricted to this interval.
  Its physical location denotes pitch number zero. -/
  root : Arc
  /-- Synchronization overhead (in age) to reach the aperture at pitch
  number i. -/
  overhead : Arc → ℤ → ℝ
  /-- Aperture defect. -/
  price : Arc → ℤ → ℝ → ℝ

namespace Scale

variable (s : Scale)

/-- Reference age. We choose a plateau here; a little larger than
`octave j`.
-/
def Q (j : ℕ) : ℝ := s.M * octave j

def winterError : ℝ := 1 / s.M ^ 100


/-- Subarc with both margins of positive width. -/
structure Guarded (b a : Arc) : Prop where
  left : a.lo + 1/s.M ≤ b.lo
  right : b.hi + 1/s.M ≤ a.hi
  long : 1/s.M ≤ b.len

end Scale

namespace Weather

variable (w : Weather)

def delta (b : Arc) (i : ℤ) (x : ℝ) : ℝ :=
  w.price b i (2*x) - w.price b i x

def defect (s : Scale) (b : Arc) (i : ℤ) (x : ℝ) : ℝ :=
  w.delta b i x + 2*s.winterError

/-- Uniform price bounds coming out of the arithmetic peel argument,
with geometry and errors simplified to powers of M. -/
structure Valid (s : Scale) : Prop where
  width : 1/s.M ≤ w.root.len
  price_nonneg : ∀ {x}, octave s.m ≤ x → 0 ≤ w.price w.root 0 x
  lower : ∀ {b}, b ≤ w.root → 1/s.M ≤ b.len → ∀ i,
    ∀ {x}, octave s.m ≤ x → -s.winterError ≤ w.delta b i x
  /-- Monotonicity of grading losses under aperture inclusion. -/
  nested : ∀ {b}, b ≤ w.root → 1/s.M ≤ b.len →
    ∀ i j {x y}, octave s.m ≤ x → x ≤ y →
    x + max (w.overhead b i) (w.overhead b j) ≤ y →
    x * w.delta b i x ≤ y * (w.delta b j y + s.winterError) ∧
    ((y-x) * octave s.m ≤ s.M * x → |w.price b i x - w.price b j y| ≤ 1/s.M)
  /-- Consequence of splitting by arc. -/
  subarc : ∀ {b}, s.Guarded b w.root → ∀ {x}, octave s.m ≤ x →
    b.len * w.defect s b 0 x ≤ w.root.len * w.defect s w.root 0 x
  /-- Absolute price estimate obtained at a deep pitch and transferred. -/
  deep : w.price w.root 0 (s.Q (s.m^70)) ≤ s.M ^ 61

def risk (s : Scale) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (2*s.m), w.defect s w.root 0 (s.Q (j+k))

/-- Plateau index. -/
def Fair (s : Scale) (j : ℕ) : Prop :=
  w.risk s j ≤ 8/s.M^2

end Weather

open Filter

namespace Frame
variable {I : Type} {U : UFrame I} (s : Frame U)

/-- A center is a choice of candidate epoch. -/
def Center (j : I → ℕ) : Prop := ∀ᶠ i in U.f, (s i).Candidate (j i)

/-- A request is legitimate for dyadic plateau selection. -/
def Valid (w : I → Weather) : Prop :=
  ∀ᶠ i in U.f, (w i).Valid (s i)

def Fair (j : I → ℕ) (w : I → Weather) : Prop :=
  ∀ᶠ i in U.f, (w i).Fair (s i) (j i)

end Frame

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

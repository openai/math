module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Marked
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Baseline.LocalAPI
public import OAI.NumberTheory.Langlands.RectangularProfile
public import OAI.NumberTheory.Langlands.GField.Restrict
public import OAI.NumberTheory.Langlands.GaloisMeasurableSpace
public import OAI.NumberTheory.Langlands.FinPlace.PlacesContact
public import OAI.NumberTheory.Langlands.AbovePrime
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# One arithmetic fold

Definitions used for P8 LOCAL comparison.
Each leg in the fold occupies a log-width-h band ending at x, packed in an active
tape at F in the inverse label slot. Bands coincide up to pitches of p.
Amplitude A = a(x)|b(g)|, no scaling by tape width. On tape, use an age unit
r. Marker slits will occur at ages distributed according to a clipped
standard Gaussian Z, r * A * (θ + Z).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure


open Probe ProbabilityTheory

/-- Clipping with allowed rounding. -/
structure Clip (f : ℝ → ℝ) (R η : ℝ) : Prop where
  odd (x) : f (-x) = -f x
  mono : Monotone f
  le (x) : |f x| ≤ R
  le_abs (x) : |f x| ≤ |x|
  approx (x) : |f x - max (-R) (min R x)| ≤ η

def m2 (f : ℝ → ℝ) : ℝ := ∫ x, f x ^ 2 ∂gaussianReal 0 1

export Annuli.Baseline (shift)

/-- Fold data: log-frequencies and labels with common bandwidth. -/
structure Fold (S : OpenSubgroup (AbsGal ℚ)) (I : Type) where
  h : ℝ
  x : I → ℝ
  g : I → S

variable {S : OpenSubgroup (AbsGal ℚ)} {I : Type}

namespace Fold

variable (s : Fold S I) (m : Modulation S) (F : GField)

def label (i : I) : F.G := (F.proj (s.g i))⁻¹

def A (i : I) : ℝ := m.a (s.x i) * |m.b (s.g i)|


/-- Leg slot profile at age y. -/
def leg (i : I) (y : ℝ) : Profile F.G :=
  .colored (s.x i - s.h) (s.x i) {s.label F i} y

/-- Admissible aligned fold. `p` rational prime. -/
structure Valid (p : Nat.Primes) : Prop where
  pos : 0 < s.h
  amp (i) : 0 < s.A m i
  align (i j) : ∃ k : ℤ, s.x j = s.x i + k * Real.log p.val
  inj (i j) : s.x i = s.x j → F.proj (s.g i) = F.proj (s.g j) → i = j
  cover (i) (g : S) : m.b g ≠ 0 → ∃ j, s.x i = s.x j ∧ F.proj g = F.proj (s.g j)

/-- Age at score t; `f` the clip. -/
def age (r θ : ℝ) (f : ℝ → ℝ) (i : I) (t : ℝ) : ℝ :=
  r * s.A m i * (θ + f t)

end Fold

/-- p-part of log root discriminant. -/
def pdiff {F : GField} (v : FinPlace F) : ℝ :=
  ∑ᶠ g, v.contact g

section bound
open Filter

/-- At one place, one finite index set, an abstract loss functional of:
* fold s
* width schedules y i t as functions of marker scores; t = raw marker
  score, standard Gaussian.

**Normalized by tape multiplier** (not by bandwidth or degree).
Typically `loss(s,y)` is total stabilized kernel length in specialization
for the tuple of slits in slot positions `s.leg F i (y i t)`.
-/
abbrev Bill (S : OpenSubgroup (AbsGal ℚ)) (I : Type) :=
  Fold S I → (I → ℝ → ℝ) → ℝ

variable [Fintype I]
variable (m : Modulation S) {F : GField} (v : FinPlace F)
variable (π : S → ℝ)

/-- Arithmetic estimate for change in loss (offset loss minus marked loss)
in one short fold, averaged on a mesh of scalar offsets.
`π` is allowed rate in natural log units at `v`, including slack;
`C` cutoff for small bandwidth (`C⁻¹`).
-/
def Estimate (f : ℝ → ℝ) (T : ℝ) (N : ℕ) (C r : ℝ) (K : Bill S I) : Prop :=
  ∀ s : Fold S I, s.Valid m F v.p → s.h ≤ C⁻¹ →
    (∑ k ∈ Finset.range N, (K s (s.age m r (shift T N k) 0) -
                              K s (s.age m r (shift T N k) f))) / N ≤
      r ^ 2 / 2 * ∑ i, s.A m i ^ 2 * (s.leg F i 1).moment *
        (π (s.g i) - pdiff v * m2 f)
end bound

section
open Filter

/-- Predicate on bills, e.g., arising from a specific spindle and entropy
marker, or all admissible geometries and all evaluated sectors.
`B` entropy word length, `M` replica count, `w` tape width.
-/
abbrev Allowed (S : OpenSubgroup (AbsGal ℚ)) :=
  (B M : ℕ) → (F : GField) → (v : FinPlace F) →
  (w : ℝ) → (I : Type) → [Fintype I] → Bill S I → Prop

variable (m : Modulation S)

/-- Local estimate at some cost `π` (depending on prime and label),
already including any slack. -/
def Bound (π : Nat.Primes → S → ℝ) (allowed : Allowed S) : Prop :=
  ∀ᶠ R : ℝ in atTop,
  ∀ B : ℕ, 0 < B →
  ∃ η : ℝ, 0 < η ∧
  ∀ᶠ M : ℕ in atTop,
  ∀ F₀ : GField,
  ∀ᶠ T : ℝ in atTop,
  ∀ᶠ N : ℕ in atTop,
  ∃ F : GField, F₀ ≤ F ∧
  ∀ v : FinPlace F,
  ∃ C : ℝ, 0 < C ∧
  ∀ f, Clip f R η →
  ∀ r w, 0 < r → C * r ≤ w →
  ∀ (I : Type) [Fintype I] (K : Bill S I),
    allowed B M F v w I K → Estimate m v (π v.p) f T N C r K

end

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure

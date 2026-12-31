module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Pen
public import OAI.NumberTheory.Langlands.Biscore.Biscore
public import OAI.NumberTheory.Langlands.ScoreLaw
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# One-position residue chambers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open ProbabilityTheory

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {R : Type} [CommRing R] {k : ℕ}

/-- Centered Gaussian score of variance v. -/
def Bell (F : Score L) (v : ℝ) : Prop :=
  0 ≤ v ∧ F.law = (ENNReal.ofReal (rk (⊤ : L))) • gaussianReal 0 v.toNNReal

/-- Bundled one-position data; marker W count k. -/
structure Chamber (R : Type) [CommRing R] (k : ℕ)
    (L : Type) [CompleteLattice L] [Ranked L] [CutOK L] where
  /-- Static hidden. -/
  H : Biscore L
  /-- Static marker. -/
  X : Block R k → Biscore L
  /-- Dynamic row. -/
  D : WX R k → R → Bool → Biscore L
  /-- Dynamic column (orient with F the positive score). -/
  F : Biscore L

namespace Chamber
variable (C : Chamber R k L)

/-- Static axis. -/
abbrev axis (i : Pen k) := C.X (block {i})

/-- Static span. -/
abbrev ray (v : Ink R k) := C.X (Submodule.span R {v})

/-- Rules needed at one position (`q` scales all variances, r hidden dimension). -/
structure Sound (r q : ℝ) : Prop where
  H_comm (A) : C.H.Comm (C.X A)
  X_comm {A B} (s : Set (Pen k)) (ha : A ≤ block s) (hb : B ≤ block sᶜ) :
    (C.X A).Comm (C.X B)
  block_comm {s} {A : Block R k} (ha : A ≤ block s) : (C.X (block s)).Comm (C.X A)
  H_bell : Bell C.H.pos (r * q)
  X_bell (A) : Bell (C.X A).pos (nlen R ↥A * q)
  modular (A B) : (C.X A).pos + (C.X B).pos =
    (C.X (A ⊔ B)).pos + (C.X (A ⊓ B)).pos

  D_pole (a u h) : (C.D a u h).neg = (C.axis .z).neg
  F_pole : C.F.neg = (C.axis .u).pos
  D_comm {a u h} {A : Block R k} (s : Set (Pen k))
      (hx : A ≤ block s) (hd : mark a u h ∈ block sᶜ) :
    (C.D a u h).Comm (C.X A)
  F_comm {A : Block R k} (ha : A ≤ block ({.u} : Set (Pen k))ᶜ) :
    C.F.Comm (C.X A)
  erase (a h) : C.H.pos + (C.D a 0 h).pos = C.H.pos + (C.ray (mark a 0 h)).pos
  erase_u (a u h) : (C.axis .u).pos + (C.D a u h).pos = (C.axis .u).pos + (C.D a 0 h).pos

  erase_w (s : Set (Fin k)) (a h) (ha : wav a ∈ block (Pen.w '' s)) :
    (C.X (block (Pen.w '' s))).pos + (C.D a 0 h).pos =
    (C.X (block (Pen.w '' s))).pos + (C.D 0 0 h).pos
  contrast (a b) :
    ((C.D a 0 false).pos + (C.D b 0 true).pos) + (C.axis .z).neg =
    (C.ray (nib .j + wav (b - a))).pos

/-- Total static heating on H and the pivots. -/
def peak : Score L := C.H.pos + (C.X (block {.z, .j})).pos

/-- Extra rules for starting the rate competition. -/
structure Seed (r q : ℝ) : Prop where
  respects (h) : (C.D 0 0 h).Respects C.peak
  bell : Bell C.peak ((r + 2) * q)
  hot {A : Block R k} (ha : A ≤ block {.z, .j}) {s : ℝ} (hs : 0 ≤ s) :
    Bell (C.peak + (C.X A).pos.scale s)
      ((r + 2 + (s^2 + 2*s) * nlen R ↥A) * q)
  cold {A : Block R k} (ha : A ≤ block {.z, .j}) {s : ℝ} (hs : 0 ≤ s) :
    Bell (C.peak + (C.X A).neg.scale s)
      ((r + 2 + (s^2 - 2*s) * nlen R ↥A) * q)

/-- Shear rule for a controller map f, intended order iso. -/
structure Shears (v : WX R k) (f : L → L) : Prop where
  row (a u h t) :
    f ((C.D a u h).pos.ge t) = (C.D (a + u • v) u h).pos.ge t
  pos {A : Block R k} (s : Set (Pen k)) (ha : A ≤ block s) (hu : .u ∉ s)
    (hv : wav v ∈ block sᶜ) (t) : f ((C.X A).pos.ge t) = (C.X A).pos.ge t
  neg {A : Block R k} (s : Set (Pen k)) (ha : A ≤ block s) (hu : .u ∉ s)
    (hv : wav v ∈ block sᶜ) (t) : f ((C.X A).neg.ge t) = (C.X A).neg.ge t

end Chamber

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table

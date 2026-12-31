module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink.Lead

/-!
# Exchange width course

Data that are kept fixed across trials at increasing scale and on refined
partitions. A collar changes only an exceptional cost and introduces a
bounded shift of the X fee relative to the Y fee.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink

structure Course (W J : Type*) where
  /-- Contact factor / offset density normalization. -/
  κ : ℝ
  /-- Uniform bound for tax times scale^m. -/
  T : ℝ
  /-- Y box packet widths per unit scale, with weights. -/
  js : Finset J
  p : J → ℝ
  v : J → W
  /-- Fixed low X width. -/
  x0 : W
  /-- High ray offsets and weights, term k+1 indexed by k < last. -/
  last : ℕ
  u : ℕ → W
  q : ℕ → ℝ
  /-- Unary total. -/
  P : W → ℝ
  /-- Mixed total per unit area. -/
  B : W → ℝ
  /-- Unary exceptional cost on the full plaque. -/
  R : W → ℝ → ℝ
  /-- Mixed exceptional cost per unit area from X. -/
  G : W → ℝ → ℝ

structure Collar (W : Type*) where
  /-- Unary exceptional cost on a smaller plaque. -/
  R : W → ℝ → ℝ
  /-- Mixed exceptional cost per unit area from Y, smaller plaque. -/
  G : W → ℝ → ℝ
  shift : ℝ

namespace Course

variable {W J : Type*} [SMul ℝ W] (D : Course W J)

structure Valid [TopologicalSpace W] (m : ℕ) : Prop where
  total : Lead (m + m) D.κ D.P D.B
  exc : ExcLead (m + m) m D.κ D.R D.G
  kappa : 0 ≤ D.κ
  tax : 0 ≤ D.T

def block (n : ℝ) (f : W → ℝ) : ℝ :=
  ∑ j ∈ D.js, D.p j * f (n • D.v j)

variable [Add W]

def high (n : ℝ) (k : ℕ) : W :=
  D.x0 + n • D.u k

def test (f : W → ℝ) : ℝ :=
  D.block 1 f + ∑ k ∈ Finset.range D.last,
    D.q k * D.block 1 (fun y => f (D.u k + y))

def error (c : Collar W) : ℝ :=
  D.test fun w => D.R w 1 - c.R w 1

/-- Y-box cost uncut / core. -/
def whole (n : ℝ) : ℝ :=
  D.block n D.P
def core (n : ℝ) : ℝ :=
  D.block n fun y => D.P y - D.R y n

/-- Mixed per area: ordinary / paid in X / collar cut in Y. -/
def ordinary (n : ℝ) (x : W) : ℝ :=
  D.block n fun y => D.B (x + y)
def paid (n : ℝ) (x : W) (z : ℝ) : ℝ :=
  D.block n fun y => D.B (x + y) - D.G (x + y) z
def band (c : Collar W) (n : ℝ) (x : W) : ℝ :=
  D.block n fun y => D.B (x + y) - c.G (x + y) n

end Course
end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink

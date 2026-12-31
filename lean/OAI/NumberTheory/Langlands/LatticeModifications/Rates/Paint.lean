module

public import OAI.NumberTheory.Langlands.Witt.Frame.FrameQ

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Play
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajDefs
public import OAI.NumberTheory.Langlands.Fr.Path
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Reel

/-!
# Presentation at one site and one packet

Public input for the mixed bill theorem. A panel of columns per
sector, lifted through a test depth. Frames are needed independently of
the chosen lifts to represent the true trajectory; cost is computed
from lifted columns.

Try using a different upper bound per slot, so a rational shear moves
the entire upper bound into the receiving row. Similarly at the bottom.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open Matrix Digit MeasureTheory Period Real
open scoped Matrix.Norms.Operator

/-- Threshold on thickness (large allowed) in all price tests. -/
def body (s : ℝ) : ℝ := pot s 0.050

/-- Test duration in the presentation for a bill in units u. -/
def depth (s u : ℝ) : ℝ := pot s 0.010 * u

/-- A presentation at one site. -/
structure Sheet (p : Nat.Primes) (ι : Type) [Fintype ι] [DecidableEq ι] where
  T : Traj p ι
  g : GL ι ℚ_[p.val]
  b : GL ι ℚ_[p.val]
  col : ℝ → Submodule (AinfC p) (ι → FrameC p)

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Sheet

variable (X Y : Sheet p ι)

/-- Columns upper bound. -/
def U : Submodule (AinfC p) (ι → FrameC p) := (Fr.cols (Fr.rat X.g).val).range

/-- Baseline rate per sector. -/
def index (u : ℝ) : ℝ :=
  (Fr.deg (X.T.M u) : ℝ) - Fr.deg (Fr.rat X.g)

/-- Arch shear `a` from X into Y. -/
def arch (a : ℚ) : Matrix ι ι ℝ :=
  (a : ℝ) • (Y.T.Λ.real * X.T.Λ.real⁻¹).val

/-- `X` is valid for a presentation at size s through duration D,
representing `T₀`. -/
structure Valid (s D : ℝ) (T₀ : Traj p ι) : Prop where
  sane : X.T.Sane
  see : T₀.See X.T 1 D
  bounds : Fr.Bounds X.g X.b X.T.M D
  thick_g : (X.T.Λ.atP X.g).Thick (body s)
  thick_b : (X.T.Λ.atP X.b).Thick (body s)
  col_le (u : ℝ) (hu : u ∈ slit p) : X.col u ≤ X.U
  lift (u : ℝ) (hu : u ∈ slit p) :
    X.col u ⊔ Fr.deep p ι (D * exp (-u)) = Fr.span (D * exp (-u)) (X.T.M u)

/-- Integral shear from X into Y. -/
structure Feeds (a : ℚ) : Prop where
  g : ∀ x ∈ lat X.g, a • x ∈ lat Y.g
  b : ∀ x ∈ lat X.b, a • x ∈ lat Y.b
  away (q : ℕ) [Fact q.Prime] (hne : q ≠ p) :
    ∀ x ∈ lat (X.T.Λ.fin q), a • x ∈ lat (Y.T.Λ.fin q)

variable {ρ : Type} (v : ρ → Sheet p ι)

/-- Arch reference in a packet: a real matrix per pair of rows. -/
abbrev Swatch (ρ ι : Type) := ρ → ρ → Matrix ι ι ℝ

/-- Arch transport and integrality for a rational brush B.
Only off-diagonal nonzero entries of B need testing. -/
structure Ready (s : ℝ) (B : Matrix ρ ρ ℚ) (F : Swatch ρ ι) : Prop where
  feeds {i j} (hne : i ≠ j) (hb : B i j ≠ 0) : (v j).Feeds (v i) (B i j)
  size {i j} (hne : i ≠ j) (hb : B i j ≠ 0) : ‖F i j‖ ≤ pot s 0.010
  near {i j} (hne : i ≠ j) (hb : B i j ≠ 0) :
    ‖(v j).arch (v i) (B i j) - F i j‖ ≤ exp (-100*s)

variable [Fintype ρ]

/-- Relative bill integrand: fee postmix, less row baselines. -/
def part (B : Matrix ρ ρ ℚ) (t : ρ → ℝ) (u : ℝ) : ℝ :=
  columnFee (exp u) (fun j => (v j).U)
      ((columns (fun j => (v j).col u)).map (rows (AinfC p) B)) t
    - ∑ j, t j * (v j).index u

/-- One packet relative fee. -/
def bill (B : Matrix ρ ρ ℚ) (t : ρ → ℝ) : ℝ :=
  ∫ u in slit p, part v B t u

end Sheet

end OAI.NumberTheory.Langlands.LatticeModifications.Rates

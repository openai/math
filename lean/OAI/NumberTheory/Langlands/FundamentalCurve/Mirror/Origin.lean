module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Curated

/-! Canonical provenance: a backed curated mantle and gluing. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Torsion
open Code
open scoped Ac Space

set_option autoImplicit false

open AlignCal Entangle Var
open scoped Matrix.Norms.Elementwise
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Tensor C] [Abel C]
variable [Space N] [Space C] {S : Stage M N C}

variable [Measured C] [TensorMeasured C]
variable [LengthComplete C]
variable [SpaceTensor C] [Wired S]
variable [Phases] [Division] [TorsionData] [UnaryLaws]

open Filter
open _root_.Topology
variable {W : Bank N}



abbrev index (M : ModeAlg) : Fin 2 → ℝ := ![M.a⁻¹,1]

variable (S)

def Origin (W : Bank N) {σ J : Type} [Fintype σ] [Fintype J]
    {X : σ → C} (p : Placard X J) :=
  ∃ (w : Ctx Noise) (_ : Nonempty w.pos) (r : Roots S w X)
    (a : Mantle (J → ℤ) r.sheet) (R : RawB r.sheet J) (i : w.pos ↪ J) (q : w.pos → ℝ),
    r.Valid ∧ a.Backed W ∧ Curated a R ∧ Glued R i q p

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

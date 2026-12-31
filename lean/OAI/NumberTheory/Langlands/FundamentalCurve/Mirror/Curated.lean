module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mosaic.Sector
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mantle
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Glue
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Laws
public import OAI.NumberTheory.Langlands.TensorMeasured

/-! Realization of the B part of joint charts. -/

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
variable [Space N] [Space C] {S : Stage M N C} {X : C} {s : Sheet S X}

variable [Measured C] [TensorMeasured C]
variable [LengthComplete C]
variable [SpaceTensor C] [Wired S]
variable [Phases] [Division] [TorsionData] [UnaryLaws]

open Filter
open _root_.Topology
variable {W : Bank N}



variable {J : Type} [Fintype J]

structure Curated (a : Mantle (J → ℤ) s) (R : RawB s J) : Prop where
  valid : R.Valid
  D : R.D = a.room.degree
  q i x : R.slope i (probeB x) = (a.tile i).q x
  units [DecidableEq J] U :
    (∀ j, a.room.degree (Pi.single j 1) U ≠ ⊥) → R.b.reg U

class Curation : Prop where
  achieve {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel N] [Tensor C] [Abel C]
    [Measured N] [Measured C] [TensorMeasured C] [LengthComplete C]
    [Space N] [Space C] [SpaceTensor C]
    {S : Stage M N C} [Wired S]
    {J : Type} [Fintype J]
    {X : C} {s : Sheet S X} (a : Mantle (J → ℤ) s) :
      S.Laws → ∃ R, Curated a R

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

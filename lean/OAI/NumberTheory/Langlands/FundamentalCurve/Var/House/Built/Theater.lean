module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Lift
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Valid
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Horizons.BoostPinned
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.BoostReal
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stay
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.StableProof

/-!
# Variation stage validity
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac NNReal Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Matching Ranked Filter Topology
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D} {g : Gallery D} {E : N}
variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [LengthComplete C]
variable {w : Ctx Noise} {X Y : M.Sq w.pos} {x : M.Probe w.pos}
variable {σ : Type} [Fintype σ] {r : Roster w E σ}

variable [TensorMeasured C] [SurfaceTheorem] [HeraldTheorem] [PriceTheorem] [GrowthTheorem]
variable [Slide.Theorem.{0,0,0}] [Slide.ChargedTheorem.{0,0,0}] [Entangle.EnergyTheory.{0}]

theorem House.Built.valid {H : House g V C} (b : H.Built)
    (vary : ∀ z, 0 < z → ∃ E : N, len N E = z) :
    H.theater.Valid b.sky where
  laws := b.laws b.tested
  pinned := Stage.Horizons.Flying.pinned b.flies
  ax := Stage.Horizons.Pinned.realAX (H := b.sky) (Stage.Horizons.Flying.pinned b.flies)
  stable := Stage.stable_of_whole (b.laws b.tested) (b.whole _)
  oracle := b.oracle vary

end OAI.NumberTheory.Langlands.FundamentalCurve.Var

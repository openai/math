module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Press
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Pad.Local
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Polar.Germ

/-!
# Iterate the two lattice updates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith Filter Set TimeGroup
open scoped Ac

variable {G : Type} [Group G]
variable {R : Arith} [R.NeutralTensor]
variable {D : R.wires.SubRightAct (TimeGroup G)}
variable {C W : R.N}

def toss (e : SeedExpr D C) (b : Bool) : SeedExpr D (C ⊗ₒ C) :=
  let l := (Pad.right C C).seed e
  let r := (Pad.left C C).seed e
  if b then .inf l r else .sup l r

def roll (e : SeedExpr D C) : (w : List Bool) → SeedExpr D (stack C w.length)
  | [] => e
  | b::w => toss (roll e w) b

def printSeed (p : Press C W) (e : SeedExpr D C) (w : List Bool) : SeedExpr D W :=
  (p.pad _).seed (roll e w)

namespace Sight

variable [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {P : PrimePlaces R}
variable (v : Sight P D) (d : ℝ) (z : TimeGroup G)

def value (e : SeedExpr D C) := v.atDepth d z (ext e)

def curves (e : SeedExpr D C) (w : List Bool) :=
  Polar.prefixCurve (v.value d z (roll e w))

variable [GermSpecAPI]

theorem value_toss (e : SeedExpr D C) (b : Bool) :
    v.value d z (toss e b) =
      let A := R.ofN C
      let L := v.γ.left A A d (v.value d z e)
      let R' := v.γ.right A A d (v.value d z e)
      if b then L ⊓ R' else L ⊔ R' := by
  unfold value
  dsimp only
  rw [Pad.eval_right, Pad.eval_left, ← Pad.ext_seed, ← Pad.ext_seed]
  cases b <;> rfl

variable {d}

theorem curve_law [SlopeTensor R] (hc : (R.ofN C).rank = 1) (hd : 0 < d) (e : SeedExpr D C) :
    Polarize.IsCurve (v.curves d z e) where
  zero w := by
    unfold curves Polar.prefixCurve
    rw [sub_zero, one_mul, v.γ.mark_of_ge _ le_rfl, inf_bot_eq, v.γ.rk_bot, zero_div]
  step w b := by
    let u := roll e w
    change Polarize.Step (Polar.prefixCurve (v.value d z u))
      (Polar.prefixCurve (v.value d z (toss u b))) b
    rw [value_toss]
    exact Polar.prefixCurve_step hd (stack_mass hc _) _ b

end Sight
end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
